import NativeParse

open CLean CLean.NativeParse

-- Arbitrary, even corrupt, dead slots from a previous declaration are
-- invisible after reset. The model must perform real stores and reads.
private def stale (cap : Nat) : Arena.State cap :=
  ⟨0xffffffff, fun _ => ⟨0xffff,31,1,8,123,123,123⟩⟩

private def parseBody (input : List Tok) (depth := 65) :=
  NativeParse.parse reference (by unfold Arena.Capacity; decide) depth
    (stale 7) ["x","y","z"] input

private def three : List Tok :=
  [.id "x",.op .sub,.id "y",.op .sub,.id "z",.op .mul,.lit 4]
private def shape : Expr :=
  .bin .sub (.bin .sub (.arg 0) (.arg 1)) (.bin .mul (.arg 2) (.lit 4))

-- Exact fit occupies slots 0 to 6, with the root at slot 6. An eighth
-- node cannot be admitted. A binary chain occupies one iteration per
-- operator while recursing only for higher-precedence operators.
example : (parseBody three 3).map (fun r => (r.body,r.index,r.arena.used)) =
    some (shape,6,7) := by decide +kernel
#guard (parseBody three 2).isNone
#guard (parseBody (three ++ [.op .bor,.lit 3])).isNone
#guard (parseBody [.lit 1] 0).isNone
#guard (parseBody [.lp,.lit 1,.rp] 1).isNone
#guard (parseBody [.lp,.lit 1,.rp] 2).isSome
#guard (parseBody [.lit (2^64)]).isNone
#guard (parseBody [.lit (2^64-1)]).isSome
#guard (parseBody [.id "absent"]).isNone
#guard (parseBody [.lp,.lit 1]).isNone
#guard (parseBody [.lit 1,.op .add]).isNone
#guard (parseBody [.lit 1,.op .le,.lit 2]).isNone
#guard (parseBody [.lit 1,.q,.lit 2,.colon,.lit 3]).isNone
#guard (parseBody [.lit 1,.op .le,.lit 2,.op .gt,.lit 3,.q,.lit 4,.colon,.lit 5]).isNone
#guard (parseBody [.id "x",.op .eq,.lit 0,.q,.lit 1,.colon,.lit 2]).isSome
#guard (parseBody [.id "x",.op .eq,.lit 0,.q,.lit 1,.lit 2]).isNone

private def check (text : String) :=
  NativeParse.checkFile reference (by unfold Arena.Capacity; decide) (stale 7) text
private def fn (name body : String) :=
  "uint64_t " ++ name ++ "(uint64_t x,uint64_t y,uint64_t z){return " ++ body ++ ";}"
private def pair := header ++ fn "cl_a" "x-y-z*4ULL" ++ fn "cl_b" "(x-y)-z*4ULL"

-- Both bodies fill the same arena. Check equality with the reference tree
-- and complete coverage of the two declarations, including the header.
example : (check pair).map (fun f => (f.functions.map Fn.body,f.labels.utf8ByteSize)) =
    some ([shape,shape],pair.utf8ByteSize) := by decide +kernel
#guard (check (pair.take (pair.length - 1))).isNone
#guard (check (pair ++ "x")).isNone
#guard (check (pair ++ "\x00")).isNone
#guard (check (pair ++ fn "cl_b" "x")).isNone
#guard (check (header ++ fn "cl_a" "x++y")).isNone
#guard (check (header ++ fn "cl_a" "x< =y?1ULL:0ULL")).isNone
#guard (check (header ++ fn "cl_a" "x<=y?1ULL:0ULL")).isSome
#guard (check (fn "cl_a" "x")).isNone
#guard (check header).isNone
