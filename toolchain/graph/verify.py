"""Two paths to the same closed proposition, both via public CLean projects.

Only typed edit data is accepted. The consumer owns the proof skeleton.
A session owns a private directory and never adopts an existing olean.
"""
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "numeric"))
import kernel
from kernel import check, agent, prove, tune
from optimize import files, save, digest

NUMERIC = """require CLean.Grid interchange totalPerm
require CLean.Numeric.Float32 ties halfUlp forward
require CLean.Numeric boundedRead destinations flattenBands interval vectorWindow scalarText registerSlot pieces
require CLean.Numeric checked ordered hoist panelIndex laneAddress visitPerm disjointWrites pipeline lookahead
require CLean.Numeric reductionTrace readTrace sources memory reductionLength noWrap transform compose values coverage correct certify
require CLean.Certificate linear matchText specialize
"""

def library(graph):
    modules = [*kernel.MODULES, "../graph/Lines.lean"]
    if graph:
        modules.extend("../graph/" + f for f in ("Graph.lean", "Code.lean"))
    return kernel.library(modules).encode()


def identity(data):
    return agent.sha(json.dumps(data, sort_keys=True, separators=(",", ":")).encode())


def manifest(src):
    pins = [p for p in sorted(src.iterdir()) if p.name not in ("inputs.sha256", "run.clean")]
    path = src / "inputs.sha256"
    path.write_text("".join(f"{digest(p)}  {p.name}\n" for p in pins))
    return f"manifest {digest(path)} inputs.sha256\n"


def literal(name, data):
    check(all(32 <= c < 127 or c == 10 for c in data), "unsupported source character")
    return ('def ' + name + ' := ' + json.dumps(data.decode()) + '\n').encode()


def owner_proof(model):
    if hasattr(model, "owner_proof"):
        return model.owner_proof()
    return f"""open CLean.Numeric CLean.Certificate
def parsed : Spec := {model.spec.lean()}
theorem original : Initial requested inputC := by
  have same : parsed = requested := by first | decide +kernel | fail "scalar graph differs from owner"
  rw [← same]
  constructor
  · first | decide +kernel | fail "invalid layout"
  · unfold C.original C.prologue
    apply matchText
    first | decide +kernel | fail "scalar C round trip"
"""


def witness(model, q):
    if hasattr(model, "witness"):
        return model.witness(q)
    # No Lean syntax from external callers. Reconstruct the term only
    # from the parsed schedule, including for negative test cases.
    check(all(re.fullmatch(r"\.(?:rows \[[0-9, ]*\]|reduce \[[0-9, ]*\]|"
                            r"registers [0-9]+|tile [0-9]+ [0-9]+|panel|pipeline|vector)", e)
              for e in q.edits), "invalid certificate syntax")
    return f"""open CLean.Numeric CLean.Certificate
def edits : List Edit := {q.lean()}
theorem accepted : Contract requested inputC outputC := by
  apply specialize requested inputC outputC edits original
  · first | decide +kernel | fail "illegal scheduling step"
  · unfold C.render C.prologue
    apply matchText
    first | decide +kernel | fail "scheduled C round trip"
"""


def inputs(model, q, data=None):
    graph = hasattr(model, "owner_proof")
    owner = {**model.owner, "Library.lean": library(graph),
             "Initial.lean": owner_proof(model).encode()}
    header = model.sources[q] if q in model.sources else kernel.generate(model.spec,[q])[0]
    if data is not None:
        header = data
    return {**owner, "kernel.h": header, "Certificate.lean": witness(model,q).encode()}


def write(root, data):
    root.mkdir(parents=True)
    for k, v in data.items():
        (root / k).write_bytes(v)


def cold(root, data, graph):
    """Self-contained project, including an independently imported exact-type audit."""
    src = root / "input"
    write(src, {**data, "Import.lean": b"import GraphOwner\n"})
    requirements = NUMERIC + (graph_requirements() if graph else "")
    contract = "CLean.Graph.Contract" if graph else "CLean.Numeric.Contract"
    recipe = manifest(src) + f"""module GraphOwner.lean
append Library.lean
append Goal.lean
source inputC scalar.h
append Initial.lean
source outputC kernel.h
{requirements}require - original
audit
module Proposal.lean
append Import.lean
append Certificate.lean
oblige accepted {contract} requested inputC outputC
audit
"""
    (src/"run.clean").write_text(recipe)
    return src


def graph_requirements():
    return (HERE/"require.txt").read_text()


def tools():
    driver = Path(os.environ.get("CLEAN", ROOT/"build/clean")).resolve()
    stage = re.search(r'/((?:darwin\.)[a-zA-Z0-9]+)" && pwd', driver.read_text())
    check(stage, "build the Apple CLean driver first")
    seed = driver.parent/stage[1]/"seed"
    lean = Path(subprocess.check_output(["elan","which","lean"],text=True).strip()
                if "LEAN" not in os.environ else shutil.which(os.environ["LEAN"])).resolve()
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    return seed, lean, dict(driver=tune.verifier_files(driver), lean=digest(lean),
                            version=version, toolchain=digest(ROOT/"lean-toolchain"))


class Session:
    """Compiled dependencies are private, pinned in memory and checked before reuse."""
    def __init__(self, graph=False):
        self.graph = graph
        self.tmp = tempfile.TemporaryDirectory(prefix="clean-session-")
        self.home = Path(self.tmp.name).resolve()
        self.seed, self.lean, self.tool = tools()
        self.core = library(graph)
        self.req = NUMERIC + (graph_requirements() if graph else "")
        self.key = identity([self.tool,agent.sha(self.core),self.req,digest(HERE/"verify.py")])
        self.caches = {}
        self.events = []
        self.modules = self.home/"trusted"
        self.modules.mkdir()
        self.base = None

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.tmp.cleanup()

    def invoke(self, root, recipe, deadline):
        src = root/"input"
        (src/"run.clean").write_text(manifest(src) + recipe)
        target = root/"proof"
        log = root/"proof.log"
        check(not target.exists(), "reused verification destination")
        env = dict(os.environ, CLEAN_VERIFY_DIR=str(self.modules), LEAN=str(self.lean))
        with log.open("xb") as f:
            ret = subprocess.run([self.seed,"verify","input/run.clean","proof"],cwd=root,
                                 env=env,stdout=f,stderr=subprocess.STDOUT,
                                 timeout=deadline-time.monotonic()).returncode
        text = log.read_text().replace(str(root.resolve())+"/","")
        log.write_text(text)
        check((target/"verified").exists()==(ret==0) and not (target/".verified").exists(),
              "receipt mismatch")
        if ret==0:
            check(files(target/"source")=={k:v for k,v in files(src).items() if k!="run.clean"},
                  "different proof snapshot")
        return ret==0

    def install(self, name, data, recipe, key, deadline):
        root = self.home/key
        write(root/"input",data)
        start = time.monotonic()
        ok = self.invoke(root, recipe, deadline)
        log = (root/"proof.log").read_text()
        check(ok,log[-1200:])
        artifact = root/"proof"/(name+".olean")
        pin = digest(artifact)
        self.events.append(dict(module=name,key=key,object=pin,log=log,
                                seconds=round(time.monotonic()-start,6)))
        return artifact,pin

    def mount(self, item):
        path,pin = item
        target = self.modules/path.name
        check(digest(path)==pin, "changed cached object")
        if not target.exists() or digest(target)!=pin:
            shutil.copyfile(path,target)
        check(digest(target)==pin, "bad import")

    def prepare(self, data, flags, deadline):
        check(data["Library.lean"]==self.core==library(self.graph),"changed library")
        check(digest(self.seed)==self.tool["driver"]["seed"] and digest(self.lean)==self.tool["lean"]
              and digest(ROOT/"lean-toolchain")==self.tool["toolchain"], "changed proof tools")
        check(all(p.name in ("GraphOwner.olean","GraphLibrary.olean") and not p.is_symlink()
                  for p in self.modules.iterdir()), "unexpected cached import")
        if not self.base:
            self.base = self.install("GraphLibrary",{"Library.lean":self.core},
                         "module GraphLibrary.lean\nappend Library.lean\n"+self.req+"audit\n",
                         self.key,deadline)
        self.mount(self.base)
        owner = {k:data[k] for k in ("Goal.lean","scalar.h","Initial.lean")}
        owner["Import.lean"] = b"import GraphLibrary\n"
        key = identity([self.key,self.base[1],flags,{k:agent.sha(v) for k,v in owner.items()}])
        if key not in self.caches:
            (self.modules/"GraphOwner.olean").unlink(missing_ok=True)
            self.caches[key] = self.install("GraphOwner",owner,
                "module GraphOwner.lean\nappend Import.lean\nappend Goal.lean\n"
                "source inputC scalar.h\nappend Initial.lean\nrequire - original\naudit\n",
                key,deadline)
        self.mount(self.caches[key])
        return key

    def verify(self, root, model, q, deadline, data=None):
        start = time.monotonic()
        src = root/"input"
        expected = inputs(model,q)
        if data is None:
            data = expected
        # The trusted generator, never a candidate, supplies the complete
        # theorem signature and proof. Only the captured C may differ.
        check(set(expected)==set(data) and all(data[k]==v for k,v in expected.items()
              if k!="kernel.h"), "changed owner or certificate")
        if not src.exists():
            write(src,data)
        check(files(src)=={k:agent.sha(v) for k,v in data.items()}, "changed input")
        key = self.prepare(data, model.flags,deadline)
        prefix = b"import GraphOwner\n"
        suffix = b"#print axioms accepted\n"
        body = prefix+literal("outputC",data["kernel.h"])+data["Certificate.lean"]+suffix
        (src/"Import.lean").write_bytes(prefix)
        (src/"Audit.lean").write_bytes(suffix)
        recipe = ("module Proposal.lean\nappend Import.lean\nsource outputC kernel.h\n"
                  "append Certificate.lean\nappend Audit.lean\ndigest "+agent.sha(body)+
                  "\naudit-embedded - 1\n")
        ok = self.invoke(root,recipe,deadline)
        return dict(ok=ok,seconds=round(time.monotonic()-start,6),log=digest(root/"proof.log"),
                    counter=None,owner=key,certificate=agent.sha(body))
