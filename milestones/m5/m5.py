#!/usr/bin/env python3
"""Generate, prove, test and time ring candidates, then independently confirm one."""
import argparse
import json
from pathlib import Path
import platform
import resource
import signal
import subprocess
import sys
import tempfile
from time import monotonic

from audit import Channel, check_lock, choose, code_key, digest, get, proof_key, submission
import generator as gen
import validator as v

ROOT=v.ROOT


class Limit(Exception):
    pass


def expired(*_):
    raise Limit("wall-clock limit")


class Budget:
    def __init__(self,config):
        self.start=monotonic()
        self.limits=config
        self.counts={"variants":0,"proof_attempts":0,"repairs":0}

    def take(self,kind):
        cfg=self.limits
        if self.counts[kind]>=cfg["max_"+kind]:
            raise Limit("limit on "+kind)
        if monotonic()-self.start>=cfg["max_seconds"]*cfg["selection_fraction"]:
            raise Limit("selection window exhausted")
        self.counts[kind]+=1


class Search:
    def __init__(self,io,seed,tmp,budget,policy):
        self.io,self.tmp,self.budget=io,tmp,budget
        self.policy=policy
        self.limits=policy["search"]
        self.cfg=dict(seed=seed,tools=v.versions(),authority=check_lock(),python=platform.python_version())
        self.source=gen.BASE_SOURCE.read_bytes()
        self.io.emit("job.json",self.cfg)
        self.module=tmp/"module"
        self.module.mkdir()
        self.olean=v.compile_core(self.module)
        self.checkpoints={}
        self.base_term=None
        self.base=None

    def tick(self,label):
        self.checkpoints[label]=round(monotonic()-self.budget.start,4)

    def validate(self,d,source,values,repair):
        """Only the invariant may change on retry. No change to terms or theorem."""
        attempts=[]
        code=code_key(source,self.cfg["tools"])
        probe=None
        for inv in ([v.WEAK,v.STRONG] if repair else [v.STRONG]):
            self.budget.take("proof_attempts")
            text=v.challenge(self.base_term,values,inv)
            key=proof_key(self.cfg["authority"],self.cfg["tools"],source,text)
            attempt=dict(invariant=inv,proof=v.sha(text.encode()),binding=key,code_key=code)
            attempts.append(attempt)
            v.require(self.olean==v.fingerprint(self.module/"Core.olean"),"cache","changed proof cache")
            try:
                audit=v.prove(d,text,self.module)
            except v.Failed as e:
                if inv!=v.WEAK or e.stage!="proof" or "omega could not prove" not in str(e) or "cap" not in str(e):
                    raise
                attempt.update(status="open",goal="destination capacity or index bound",
                               diagnostic=str(e).split("'RingProof.")[0].strip())
                self.budget.take("repairs")
                # Compile only, without running an unproved executable.
                v.run(d,[v.CC,*v.FLAGS,"-c","src/ring.c","-o","probe.o"],"compile")
                probe=v.fingerprint(d/"probe.o")
                attempt["object"]=probe
                continue
            attempt.update(status="checked")
            return audit,attempts,probe
        raise Limit("unresolved invariant")

    def reject_mutant(self):
        # A missing release can preserve all the words in a ring and still leak.
        # It must reach Lean, fail there and never enter a native test or a timer.
        d=self.tmp/"missing_release"
        d.mkdir()
        v.prepare(d)
        source=gen.generate(*gen.BASE,release=False)
        self.io.emit("negative/submission/ring.c",source)
        v.require(submission(self.io.path/"negative/submission")==source,"binding","control changed")
        fields=v.extract(d,source)
        v.require(digest(fields)==digest({**self.base_term,"release":False}),"binding","incorrect mutation")
        self.budget.take("proof_attempts")
        proof=v.challenge(self.base_term,fields,v.STRONG)
        try:
            v.prove(d,proof,self.module)
        except v.Failed as e:
            v.require(e.stage=="proof" and "error:" in str(e) and
                      ("candidate.release = true" in str(e) or "unsolved goals" in str(e)),
                      "control",str(e))
            self.io.emit("negative/record.json",dict(status="rejected",source=v.sha(source),
                term=fields,proof=v.sha(proof.encode()),diagnostic=str(e).split("'RingProof.")[0].strip()))
            return
        raise v.Failed("control","missing-release candidate was accepted")

    def candidate(self,index,gene):
        if index:
            self.budget.take("variants")
        label="v"+str(index) if index else "base"
        d=self.tmp/label
        d.mkdir()
        v.prepare(d)
        data=gen.generate(*gene)
        if not index:
            v.require(data==self.source,"binding","wrong incumbent")
        self.io.emit(label+"/submission/ring.c",data)
        source=submission(self.io.path/label/"submission")
        v.require(source==data and check_lock()==self.cfg["authority"],"authority","job changed")
        values=v.extract(d,source)
        expected=dict(mask=gene[0],split=gene[1],cutoff=gene[2],release=True)
        v.require(digest(values)==digest(expected),"binding","ring strategy mismatch")
        if not index:
            self.base_term=values
        audit,attempts,probe=self.validate(d,source,values,index==1)
        build=v.compile_one(d,source)
        if probe:
            v.require(build["object"]==probe and attempts[0]["binding"]!=attempts[1]["binding"],
                      "binding","repair changed code or reused stale proof")
        if index:
            v.require(build["native"]==self.base["build"]["native"],"native","trace mismatch")
        row=dict(index=index,gene=list(gene),source=v.sha(source),term=values,attempts=attempts,
                 build=build,audit=audit,status="incumbent")
        if index:
            if build["text_bytes"]>self.policy["promotion"]["max_text_bytes"]:
                row["status"]="size"
            else:
                raw_hash,metrics=self.io.pair(label+"/samples.json",self.tmp/"base",d,
                    self.cfg["seed"]*100+index,False,self.base["build"],build,self.policy)
                row.update(status="screened",samples=raw_hash,analysis=metrics)
        self.io.emit(label+"/record.json",row)
        self.tick(label)
        print(label, gene, row["status"], build["text_bytes"], round(row.get("analysis",{}).get("score",1),4),
              flush=True)
        return row

    def run(self):
        seed=self.cfg["seed"]
        self.base=self.candidate(0,gen.BASE)
        self.reject_mutant()
        start=gen.initial(self.limits,seed)
        rows=[]
        for j in range(self.limits["explore"]+self.limits["exploit"]):
            if j<len(start):
                gene=start[j]
            else:
                parent=tuple(choose(rows)["gene"])
                gene=gen.neighbor(self.limits,seed,[tuple(r["gene"]) for r in rows],parent)
            rows.append(self.candidate(j+1,gene))
        best=choose(rows)
        freeze=dict(job=digest(self.cfg),screens=digest(rows),incumbent=digest(self.base),
                    finalist=best["index"],binding=digest(best),policy=digest(self.policy))
        self.io.emit("freeze.json",freeze)
        self.tick("finalist_frozen")
        cmd=[sys.executable,"-I","-B","-c",
             "import sys,runpy;sys.path.insert(0,sys.argv.pop(1));runpy.run_module('review',run_name='__main__')",
             str(ROOT),str(self.io.path)]
        if self.io.replay:
            cmd.append("--replay")
        out=v.run(self.tmp,cmd,"review",timeout=215)
        result=json.loads(out)
        self.tick("review")
        v.require(result["freeze"]==digest(freeze),"binding","independent review disagreed")
        self.io.seen.update(("holdout.json","Finalist.lean"))
        self.io.emit("result.json",result)
        if not self.io.replay:
            stats=dict(seconds_from_start=self.checkpoints,
                       max_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        else:
            stats=get(self.io.path/"run_stats.json")
        self.io.emit("run_stats.json",stats)
        self.io.emit("budget.json",self.budget.counts)
        self.io.emit("receipts.json",{p:v.fingerprint(self.io.path/p) for p in sorted(self.io.seen)})
        self.io.closed()
        a=result["analysis"]
        print("Finalist",best["index"],"speedup",round(a["score"],4),
              "CI",[round(a[k],4) for k in ("lower","upper")],"worst upper",
              round(a["worst_upper"],4),result["decision"],"elapsed",self.checkpoints["review"],flush=True)
        return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=["search","replay"])
    parser.add_argument("directory",type=Path)
    parser.add_argument("--seed",type=int)
    opt=parser.parse_args()
    replay=opt.mode=="replay"
    if replay and opt.seed is not None:
        parser.error("replay uses the recorded seed")
    if not replay and (opt.seed is None or not 0<opt.seed<2**32):
        parser.error("search needs a positive 32-bit --seed")
    check_lock()
    policy=json.loads((ROOT/"policy.json").read_bytes())
    io=Channel(opt.directory,replay)
    seed=get(io.path/"job.json")["seed"] if replay else opt.seed
    budget=Budget(policy["search"])
    signal.signal(signal.SIGALRM,expired)
    signal.alarm(budget.limits["max_seconds"])
    try:
        with tempfile.TemporaryDirectory() as tmp:
            Search(io,seed,Path(tmp),budget,policy).run()
    except (Limit, v.Failed, OSError, ValueError, subprocess.SubprocessError) as e:
        if not replay:
            io.emit("stopped.json",{"status":"retain","reason":str(e)[:2000],"counts":budget.counts})
        raise
    finally:
        signal.alarm(0)


if __name__=="__main__":
    main()
