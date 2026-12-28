import Lean.Elab.Command

/-!
An independent replay of machine.c's byte selection. A witness consists of
the whole file, two section indices and the displacement of the first checked
function within .text. The kernel reads the ELF fields from the file again.
No parser result, offset, symbol size or section name is trusted.
-/
namespace CLean.Elf

/-- Little-endian 512-byte naturals in a search tree keep terms shallow even
    for linked binaries. Page lookup defines how to interpret every tree. -/
inductive Pages where
  | page (word : Nat)
  | split (pivot : Nat) (lo hi : Pages)

def Pages.get : Pages → Nat → Nat
  | .page word, _ => word
  | .split pivot lo hi, n => if n < pivot then lo.get n else hi.get n

structure File where
  size : Nat
  pages : Pages

/-- Independent IO check during generation. Replay of a renamed certificate
    is self-contained, even after its linked candidate has been installed. -/
def reread (file : File) (name : String) : Lean.Elab.Command.CommandElabM Unit := do
  let src : System.FilePath := ← Lean.getFileName
  if src.fileName == some "Candidate.lean" then
    let path := src.parent.getD "." / name
    let raw ← IO.FS.readBinFile path
    unless raw.size == file.size do throwError "ELF size differs at {path}"
    for i in [0:(raw.size+511)/512] do
      let mut page := 0
      let stop := min raw.size ((i+1)*512)
      for j in [i*512:stop] do
        page := page * 256 + raw[stop-1-(j-i*512)]!.toNat
      unless file.pages.get i == page do throwError "ELF page {i} differs at {path}"

def File.read (f : File) (pos width : Nat) : Nat :=
  let page := pos / 512
  let low := f.pages.get page / 2^(pos % 512 * 8)
  let word := if pos % 512 + width ≤ 512 then low
              else low + f.pages.get (page+1) * 2^((512-pos%512)*8)
  word % 2^(width*8)

/-- The actual bytes, as read from consecutive positions of a whole ELF. -/
def File.slice (f : File) (p : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => f.read p 1 :: f.slice (p+1) n

private def same (f : File) (p : Nat) : List Nat → Bool
  | [] => true
  | x::xs => f.read p 1 == x && same f (p+1) xs

private theorem same_slice {f : File} {p : Nat} {xs : List Nat} (h : same f p xs = true) :
    f.slice p xs.length = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_cons, File.slice, h.1, ih h.2]

structure Image where
  file : File
  text : Nat
  symtab : Nat
  displacement : Nat

abbrev Symbols := List (String × List Nat)
def code (syms : Symbols) := syms.flatMap Prod.snd

namespace Image

def sh (a : Image) (i : Nat) := a.file.read 40 8 + i * 64
def off (a : Image) (i : Nat) := a.file.read (a.sh i + 24) 8
def len (a : Image) (i : Nat) := a.file.read (a.sh i + 32) 8
def addr (a : Image) := a.file.read (a.sh a.text + 16) 8
def start (a : Image) := a.off a.text + a.displacement
def names (a : Image) := a.file.read (a.sh a.symtab + 40) 4
def count (a : Image) := a.file.read 60 2

private def strings (a : Image) (i : Nat) : Bool :=
  0 < i && i < a.count && a.file.read (a.sh i+4) 4 == 3 &&
  a.off i + a.len i ≤ a.file.size && a.len i > 0 &&
  a.file.read (a.off i + a.len i - 1) 1 == 0

private def named (a : Image) (tab pos : Nat) (s : String) : Bool :=
  let bytes := s.toList.map Char.toNat
  pos + bytes.length < a.len tab &&
    same a.file (a.off tab + pos) (bytes ++ [0])

private def sectionOk (a : Image) (linked : Bool) (i : Nat) : Bool :=
  let shstr := a.file.read 62 2
  let name := a.file.read (a.sh i) 4
  let kind := a.file.read (a.sh i+4) 4
  let flags := a.file.read (a.sh i+8) 8
  name < a.len shstr &&
    (kind == 8 || a.off i + a.len i ≤ a.file.size) &&
    ((kind == 2) == (i == a.symtab)) &&
    ((kind != 4 && kind != 9) || a.file.read (a.sh i+44) 4 != a.text) &&
    (a.named shstr name ".text" == (i == a.text)) &&
    if i == a.text then kind == 1 && flags == 6 && (linked || a.addr == 0)
    else linked || flags / 4 % 2 == 0

private def mapping (a : Image) : Bool :=
  let f := a.file
  let start := f.read 32 8
  let n := f.read 56 2
  let endAddr := a.addr + a.len a.text
  let loads := (List.range' start n 56).filter fun h => f.read h 4 == 1
  let hits := loads.filter fun h =>
    let v := f.read (h+16) 8
    v < endAddr && a.addr < v + f.read (h+40) 8
  f.read 54 2 == 56 && 0 < n && n ≤ 4096 && start + 56*n ≤ f.size &&
  endAddr < 2^64 &&
  (loads.all fun h =>
    let mem := f.read (h+40) 8
    let bytes := f.read (h+32) 8
    bytes ≤ mem && f.read (h+16) 8 + mem < 2^64 && f.read (h+8) 8 + bytes ≤ f.size) &&
  match hits with
  | [h] =>
    let v := f.read (h+16) 8
    let p := f.read (h+8) 8
    f.read (h+4) 4 % 2 == 1 && v ≤ a.addr && p ≤ a.off a.text &&
    a.addr - v == a.off a.text - p && endAddr ≤ v + f.read (h+32) 8
  | _ => false

private def headers (a : Image) (linked : Bool) : Bool :=
  let f := a.file
  let kind := f.read 16 2
  64 ≤ f.size && f.size ≤ 4*1024*1024 &&
  same f 0 [127,69,76,70,2,1,1] && f.read 18 2 == 62 &&
  f.read 20 4 == 1 && f.read 52 2 == 64 && f.read 58 2 == 64 &&
  (if linked then kind == 2 || kind == 3 else kind == 1) &&
  0 < a.text && a.text < a.count && 0 < a.symtab && a.symtab < a.count &&
  a.count ≤ 4096 && a.sh a.count ≤ f.size &&
  a.strings (f.read 62 2) && a.strings a.names &&
  (List.range' 1 (a.count-1)).all (a.sectionOk linked) &&
  f.read (a.sh a.symtab+56) 8 == 24 &&
  24 ≤ a.len a.symtab && a.len a.symtab ≤ 24*4096 && a.len a.symtab % 24 == 0 &&
  same f (a.off a.symtab) (List.replicate 24 0) &&
  0 < a.len a.text && (if linked then a.mapping else a.len a.text ≤ 4096)

private def symbols (a : Image) :=
  List.range' (a.off a.symtab + 24) (a.len a.symtab / 24 - 1) 24

-- Filter the full table once. Every checked name has the cl_ prefix.
private def functions (a : Image) :=
  a.symbols.filter fun s =>
    let pos := a.file.read s 4
    pos + 3 < a.len a.names && a.file.read (a.off a.names + pos) 3 == 0x5f6c63

private def validName (name : String) : Bool :=
  name.length < 64 && name.toList.all fun c =>
    c == '_' || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')

def entries (a : Image) (name : String) :=
  if validName name then a.functions.filter fun s => a.named a.names (a.file.read s 4) name
  else []

private def covers (a : Image) (pos : Nat) : Symbols → Bool
  | [] => true
  | (name,bytes)::rest =>
    match a.entries name with
    | [s] =>
      0 < bytes.length && bytes.length ≤ 1024 &&
      a.file.read (s+4) 1 == 0x12 && a.file.read (s+6) 2 == a.text &&
      a.file.read (s+8) 8 == a.addr + pos && a.file.read (s+16) 8 == bytes.length &&
      a.covers (pos + bytes.length) rest
    | _ => false

private def table (a : Image) (linked : Bool) (syms : Symbols) : Bool :=
  (a.symbols.all fun s => a.file.read s 4 < a.len a.names) &&
  (if linked then a.displacement + (code syms).length ≤ a.len a.text
   else
    let real := a.symbols.filter fun s =>
      let info := a.file.read (s+4) 1
      info != 3 && info != 4
    a.displacement == 0 && (code syms).length == a.len a.text && real.length == syms.length) &&
  a.covers a.displacement syms

def check (a : Image) (linked : Bool) (syms : Symbols) : Bool :=
  !syms.isEmpty && syms.length ≤ 128 && a.headers linked && a.table linked syms &&
  a.start + (code syms).length ≤ a.file.size && same a.file a.start (code syms)

theorem contents {a : Image} {linked : Bool} {syms : Symbols} (h : a.check linked syms = true) :
    a.start + (code syms).length ≤ a.file.size ∧
    a.file.slice a.start (code syms).length = code syms := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, same_slice h.2⟩

theorem linked_bytes {obj exe : Image} {syms : Symbols}
    (ho : obj.check false syms = true) (he : exe.check true syms = true) :
    obj.file.slice obj.start (code syms).length =
      exe.file.slice exe.start (code syms).length := by
  rw [(contents ho).2, (contents he).2]

private theorem separate {f : File} {p : Nat} {xs ys : List Nat}
    (h : same f p (xs ++ ys) = true) :
    same f p xs = true ∧ same f (p+xs.length) ys = true := by
  induction xs generalizing p with
  | nil => exact ⟨rfl,h⟩
  | cons x xs ih =>
    simp only [List.cons_append, same, Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := ih h.2
    refine ⟨by simp only [same,h.1,a,Bool.and_self],?_⟩
    rw [List.length_cons, show p + (xs.length+1) = p+1+xs.length by omega]
    exact b

/-- A named, unique symbol table record of the right kind and section.
    Both its virtual address and its exact bytes refer to the same range. -/
def Recorded (a : Image) (sym : String × List Nat) : Prop :=
  ∃ row offset, a.entries sym.1 = [row] ∧
    a.file.read (row+4) 1 = 0x12 ∧ a.file.read (row+6) 2 = a.text ∧
    a.file.read (row+8) 8 = a.addr + offset ∧
    a.file.read (row+16) 8 = sym.2.length ∧
    a.displacement ≤ offset ∧ offset + sym.2.length ≤ a.len a.text ∧
    a.file.slice (a.off a.text+offset) sym.2.length = sym.2

private theorem recordedAt {a : Image} {pos : Nat} {syms : Symbols}
    (lo : a.displacement ≤ pos) (hi : pos + (code syms).length ≤ a.len a.text)
    (rows : a.covers pos syms = true)
    (bytes : same a.file (a.off a.text + pos) (code syms) = true) :
    ∀ sym ∈ syms, a.Recorded sym := by
  induction syms generalizing pos with
  | nil => simp
  | cons pair rest ih =>
    rcases pair with ⟨name,xs⟩
    change same _ _ (xs ++ code rest) = true at bytes
    change pos + (xs ++ code rest).length ≤ _ at hi
    rw [List.length_append] at hi
    obtain ⟨here,there⟩ := separate bytes
    rw [Nat.add_assoc] at there
    rw [covers] at rows
    split at rows
    · rename_i row entry
      simp only [Bool.and_eq_true, beq_iff_eq] at rows
      obtain ⟨⟨⟨⟨⟨_,kind⟩,sec⟩,addr⟩,size⟩,next⟩ := rows
      intro sym mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact ⟨row,pos,entry,kind,sec,addr,size,lo,by dsimp; omega,same_slice here⟩
      · exact ih (pos := pos+xs.length) (by omega) (by omega) next there _ tail
    · contradiction

theorem recorded {a : Image} {linked : Bool} {syms : Symbols} (h : a.check linked syms = true) :
    ∀ sym ∈ syms, a.Recorded sym := by
  simp only [check, table, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_,⟨⟨_,span⟩,rows⟩⟩,_⟩,bytes⟩ := h
  apply recordedAt (Nat.le_refl _) _ rows bytes
  split at span
  · exact of_decide_eq_true span
  · simp only [Bool.and_eq_true, beq_iff_eq] at span
    rw [span.1.1, Nat.zero_add, span.1.2]
    exact Nat.le_refl _

end Image
end CLean.Elf

namespace CLean.Elf.Reader

/-- CLean's scalar `cl_room` is the single gate for slicing C buffers.
    The release proof instantiates this interface with the checked function. -/
abbrev Room := UInt64 → UInt64 → UInt64 → UInt64
def Contract (room : Room) : Prop :=
  ∀ pos n cap, room pos n cap ≠ 0 ↔ pos.toNat + n.toNat ≤ cap.toNat

def source : String :=
  "#include \"internal.h\"\n#include \"checked.h\"\n#include <stdint.h>\n" ++
  "#include <stdlib.h>\n#include <string.h>\n\n" ++
  "struct bytes {\n    const unsigned char *data;\n    size_t size;\n};\n" ++
  "static struct bytes slice(struct bytes b,uint64_t pos,uint64_t n) {\n" ++
  "    if (!cl_room(pos,n,b.size)) reject(\"ELF range outside object\");\n" ++
  "    return (struct bytes){b.data+pos,n};\n}\n"

structure Certified (src : String) (room : Room) : Prop where
  reader : src.toList.take source.length = source.toList
  exact : Contract room
  endpoint : ∀ pos n cap, room pos n cap ≠ 0 →
    pos ≤ cap ∧ (pos+n).toNat = pos.toNat+n.toNat ∧ pos+n ≤ cap
  nested : ∀ pos n cap i k, room pos n cap ≠ 0 → room i k n ≠ 0 →
    (pos+i).toNat = pos.toNat + i.toNat ∧ room (pos+i) k cap ≠ 0 ∧
    ∀ j < k.toNat, pos.toNat + i.toNat + j < cap.toNat

theorem certify (src : String) {room : Room}
    (bound : src.toList.take source.length = source.toList)
    (ok : Contract room) : Certified src room := by
  refine ⟨bound,ok,?_,?_⟩
  · intro pos n cap h
    have edge := (ok pos n cap).mp h
    have lim := cap.toNat_lt
    rw [UInt64.le_iff_toNat_le,UInt64.le_iff_toNat_le,UInt64.toNat_add,
        Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega,rfl,edge⟩
  · intro pos n cap i k outer inner
    have edge := (ok pos n cap).mp outer
    have sub := (ok i k n).mp inner
    have lim := cap.toNat_lt
    rw [ok, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,by omega,by intro j hj; omega⟩

end CLean.Elf.Reader
