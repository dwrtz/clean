"""Fresh process for independent admission of a frozen pair and the holdout decision."""
import argparse
import tempfile
import json
import secrets
from pathlib import Path
import sys

import validator as v
from audit import (choose, submission, check_lock, get, digest, validate_pair, decision)
from bench import measure

ROOT=v.ROOT


def frozen_pair(ev):
    policy=json.loads((ROOT/"policy.json").read_bytes())
    cfg=get(ev/"job.json")
    v.require(check_lock()==cfg["authority"] and v.versions()==cfg["tools"],"authority","job authority differs")
    base=get(ev/"base/record.json")
    v.require(policy["promotion"]["required_holdouts"]==1,"authority","exactly one holdout required")
    limits=policy["search"]
    count=limits["explore"]+limits["exploit"]
    v.require(count<=limits["max_variants"],"authority","excess search budget")
    screens=[]
    for j in range(1,count+1):
        folder=ev/f"v{j}"
        row=get(folder/"record.json")
        v.require(row["index"]==j,"binding","wrong index")
        if row["status"]=="screened":
            raw=get(folder/"samples.json")
            value=validate_pair(raw,base["build"],row["build"],policy,cfg["seed"]*100+j,False)
            v.require(digest(row["analysis"])==digest(value) and row["samples"]==raw["sha256"],
                      "binding","changed screening result")
            v.require(row["build"]["text_bytes"]<=policy["promotion"]["max_text_bytes"],
                      "binding","ineligible screen")
        else:
            v.require(row["status"]=="size" and row["build"]["text_bytes"]>
                      policy["promotion"]["max_text_bytes"],"binding","unexplained exclusion")
        screens.append(row)
    best=choose(screens)
    frozen=get(ev/"freeze.json")
    expected=dict(job=digest(cfg),screens=digest(screens),incumbent=digest(base),
                  finalist=best["index"],binding=digest(best),policy=digest(policy))
    v.require(frozen==expected,"binding","invalid freeze or finalist")
    return policy,base,best,frozen


def rebuild(ev,d,base,best):
    binaries=[]
    terms=[]
    sources=[]
    for label,item in [("base",base),("v"+str(best["index"]),best)]:
        raw=submission(ev/label/"submission")
        if label=="base":
            v.require(raw==(ROOT/"baseline/ring.c").read_bytes(),"binding","wrong incumbent")
        v.require(v.sha(raw)==item["source"],"binding","wrong submission")
        job=d/label
        job.mkdir()
        v.prepare(job)
        term=v.extract(job,raw)
        v.require(term==item["term"],"binding","AST drift")
        terms.append(term)
        binaries.append(job)
        sources.append(raw)
    code=v.challenge(*terms,v.STRONG)
    audit=v.prove(d,code)  # no imported search modules
    proof=(d/"Checked.lean").read_bytes()
    v.require(v.sha(code.encode())==best["attempts"][-1]["proof"] and audit==best["audit"],
              "binding","proof or axiom report drift")
    for job,raw,item in zip(binaries,sources,(base,best)):
        build=v.compile_one(job,raw)
        v.require(build==item["build"],"binding","rebuilt native artifacts differ")
    v.require(base["build"]["native"]==best["build"]["native"],"native","trace mismatch")
    return binaries,proof


def confirm(ev,replay):
    policy,left,right,freeze=frozen_pair(ev)
    with tempfile.TemporaryDirectory() as tmp:
        builds,proof=rebuild(ev,Path(tmp),left,right)
        target=ev/"Finalist.lean"
        sample=ev/"holdout.json"
        if replay:
            v.require(target.read_bytes()==proof,"binding","standalone proof changed")
            data=get(sample)
            seed=data["seed"]
            v.require(data["freeze"]==digest(freeze),"binding","holdout for another freeze")
        else:
            # No holdout data is generated until the exact binary pair is frozen and rebuilt.
            v.require(not target.exists() and not sample.exists(),"authority","confirmation already used")
            seed=secrets.randbits(62)+(1<<62)
            with target.open("xb") as f:
                f.write(proof)
            target.chmod(0o444)
            raw=measure.collect(builds[0]/"runner",builds[1]/"runner",seed,True)
            data=dict(freeze=digest(freeze),seed=seed,raw=raw)
            with sample.open("xb") as f:
                f.write(v.encode(data))
            sample.chmod(0o444)
        v.require(type(seed) is int and 2**62<=seed<2**63,"binding","invalid holdout namespace")
        analysis=validate_pair(data["raw"],left["build"],right["build"],policy,seed,True)
        verdict=decision(analysis,right["build"]["text_bytes"],policy)
        v.require(check_lock()==get(ev/"job.json")["authority"],"authority","inputs changed")
        return dict(freeze=digest(freeze),standalone=v.sha(proof),holdout=digest(data),
                    analysis=analysis,decision=verdict)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory",type=Path)
    ap.add_argument("--replay",action="store_true")
    args=ap.parse_args()
    print(json.dumps(confirm(args.directory.resolve(),args.replay),sort_keys=True))
