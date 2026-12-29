"""Use the c024b2c algorithms with the same Apple platform adapters as the candidate."""
import shutil
import subprocess
from pathlib import Path

rev = "c024b2c1791406b258f1dffff4f79542be2b871e"
src = Path("build/verified/source")
out = Path("build/before")
out.mkdir(exist_ok=True)


def original(name):
    return subprocess.check_output(["git", "show", f"{rev}:examples/blood/{name}"])


for f in ("cjq.c", "query.c", "search.c"):
    if original(f) != (src / f).read_bytes():
        raise ValueError("baseline expects unchanged " + f)
if Path("tune/defaults").read_bytes() != original("tune/defaults"):
    raise ValueError("baseline assumes plan 3 for cgrep and plan 6 for cjq")
old = original("cgrep.c").decode()
new = (src / "cgrep.c").read_text()
# Share the Darwin libc fallback, NEON primitives and Darwin directory walker.
compat = new[new.index("#ifdef __APPLE__"):new.index('#include "tree.h"')]
old = old.replace('#include "tree.h"', compat + '#include "tree.h"')
old = old.replace("#include <immintrin.h>", '#include "bytevec.h"')
old = old.replace("_mm256_loadu_si256((const __m256i_u *)", "load32(")
for op, native in (("set1_epi8", "splat"), ("movemask_epi8", "mask"),
                   ("and_si256", "and"), ("or_si256", "or"),
                   ("cmpeq_epi8", "eq"), ("cmpgt_epi8", "gt"), ("add_epi8", "add")):
    old = old.replace("_mm256_" + op, native + "32")
old = old.replace("__m256i", "bytes32").replace("_subborrow_u64", "borrow64")
# Both builds take the ordinary 32-byte path. Drop AVX-512, inotify and prefaulting.
attr = '__attribute__((target("avx512f,avx512bw")))'
old = (old[:old.index(attr)] + "#define wide_mask(a,b,c) block_mask(a,b,c,1)\n" +
       old[old.index("/* Align the last byte"):])
old = old[:old.index(attr)] + old[old.index("enum direction {"):]
old = (old[:old.index('__builtin_cpu_supports("avx512bw")')] +
       old[old.index("count_pair(s, p, length, 0);"):])
old = old.replace('#include "index.h"', '').replace('return ix_main(argc,argv);', 'return 2;')
old = old.replace("flags |= MAP_POPULATE;", "flags |= 0;")
(out / "cgrep.c").write_text(old)
shutil.copy(src / "g3.c", out)
