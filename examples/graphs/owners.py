"""Check independently maintained scalar C and Lean before the first measurement."""
from pathlib import Path
import os
import sys
import time
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]/"toolchain/graph"))
import opt

TRANSFER=("sharpen","resize","dense","softmax","layernorm","butterfly",
          "sparse","wave","composite","stereo")
PROJECTS=("distances","center",*TRANSFER)


def project(name):
    return HERE.parent/"numeric/distances" if name=="distances" else HERE/name


def test():
    opt.frozen()
    with opt.Session(True) as session:
        for name in PROJECTS:
            m=opt.Model(project(name))
            with tempfile.TemporaryDirectory() as tmp:
                folder=Path(tmp)
                deadline=time.monotonic()+120
                proof=session.verify(folder,m,m.pool["incumbent"],deadline)
                opt.check(proof["ok"],(folder/"proof.log").read_text()[-1000:])
                opt.check(opt.agent.build(folder,os.getenv("CC","clang"),m.flags,deadline),
                          (folder/"test.log").read_text()[-600:])
                print(name,"verified scalar and independent oracle",flush=True)


if __name__=="__main__":
    test()
