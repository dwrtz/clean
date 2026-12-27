namespace F_bump

-- The old prefix is copied into zero-filled storage before setting the new bin.
def expanded (a : Args) : Buf :=
  ((Buf.zero (a.p_i + 1)).copyPrefix a.p_c.f_bins.buf a.p_c.f_width).put a.p_i 1

theorem expanded_ok (a : Args) (ok : Good a.p_c) (fits : a.p_i + 1 ≤ maxWord / 8) :
    (expanded a).ok := by
  have same : a.p_c.f_width = a.p_c.f_bins.buf.size := ok.2
  have src : a.p_c.f_width ≤ a.p_c.f_bins.buf.size := by omega
  exact Buf.ok_put (Buf.copyPrefix_ok (Buf.zero_ok fits) ok.1.1.2 src) _ (by decide)

theorem expanded_count (a : Args) (outside : ¬ a.p_i < a.p_c.f_width)
    (h : Heap) (buf : h.buf = expanded a) :
    incremented a ⟨⟨h, a.p_i + 1⟩, a.p_i⟩ := by
  refine ⟨rfl, fun j => ?_⟩
  by_cases target : j = a.p_i
  · subst j
    simp [count, buf, expanded, outside]
  by_cases present : j < a.p_i + 1
  · simp [count, buf, expanded, target, present, Buf.put_other _ _ _ _ target]
  · have absent : ¬ j < a.p_c.f_width := by omega
    simp [count, target, present, absent]

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_c.f_bins.ok := hv.1.1.1
  have size : a.p_c.f_width = a.p_c.f_bins.buf.size := hv.1.2
  by_cases inside : a.p_i < a.p_c.f_width
  · have index : a.p_i < a.p_c.f_bins.buf.size := by omega
    have read := Heap.load_live h.1.1 index
    by_cases full : a.p_c.f_bins.buf.data a.p_i = 18446744073709551615
    · refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
      · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.eq, CL.lit, CL.ret,
          inside, read, full]
      · simp [post, init, count, inside, full, maxWord]
    have bound := h.2.2 a.p_i index
    have fits : a.p_c.f_bins.buf.data a.p_i + 1 ≤ maxWord := by
      unfold maxWord at *
      omega
    let b := a.p_c.f_bins.buf.put a.p_i (a.p_c.f_bins.buf.data a.p_i + 1)
    let k := {a.p_c.f_bins with buf := b}
    refine ⟨0, ⟨⟨⟨k, a.p_c.f_width⟩, a.p_i⟩, permit, false⟩, true, ?_, ?_, ?_⟩
    · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.eq, CL.lit, CL.ret,
        CL.skip, CL.add, inside, read, full, fits, Heap.store_live h.1.1 index, k, b]
    · exact ⟨⟨Heap.store_ok h fits (Heap.store_live h.1.1 index _), hv.1.1.2⟩, size⟩
    · rw [post, if_pos inside, if_neg (by simpa [count, inside, maxWord] using full)]
      refine ⟨rfl,rfl,rfl,rfl,rfl,fun j => ?_⟩
      by_cases target : j = a.p_i
      · subst j
        simp [count, k, b, inside]
      · simp [count, k, b, target, Buf.put_other _ _ _ _ target]
  by_cases huge : a.p_i ≥ 2305843009213693951
  · refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ge, CL.lit, CL.ret,
        CL.skip, inside, huge]
    · simp [post, init, inside, maxWord, huge]
  have words : a.p_i + 1 ≤ maxWord / 8 := by unfold maxWord; omega
  have fits : a.p_i + 1 ≤ maxWord := by unfold maxWord; omega
  have amount : a.p_c.f_width ≤ a.p_i + 1 := by omega
  cases permit with
  | false =>
    refine ⟨0, init a false, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ge, CL.lit, CL.ret,
        CL.skip, CL.add, inside, huge, fits, Heap.alloc, h.1.2.1, words]
    · simp [post, init, inside, maxWord, huge]
  | true =>
    let k : Heap := ⟨a.p_c.f_bins.issued+1, a.p_c.f_bins.issued, expanded a, none, false⟩
    refine ⟨0, ⟨⟨⟨k,a.p_i+1⟩,a.p_i⟩, true, true⟩, true, ?_, ?_, ?_⟩
    · have src : a.p_c.f_width ≤ a.p_c.f_bins.buf.size := by omega
      by_cases empty : a.p_c.f_bins.buf.size = 0
      · have old : a.p_c.f_width = 0 := size.trans empty
        simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ge, CL.lit, CL.ret,
          CL.skip, CL.add, CL.assign, inside, huge, fits, words, h.1.1, h.1.2.1,
          Heap.alloc, Heap.copy, Heap.freshStore, Heap.free, Heap.install,
          empty, old, h.1.empty empty, k, expanded]
      · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ge, CL.lit, CL.ret,
          CL.skip, CL.add, CL.assign, inside, huge, fits, words, h.1.1, h.1.2.1,
          Heap.alloc, Heap.copy, Heap.freshStore, Heap.free, Heap.install,
          empty, src, amount, h.1.live empty, k, expanded]
    · exact ⟨⟨Heap.installed_ok _ (expanded_ok a hv.1 words) (Nat.zero_lt_succ _), fits⟩, rfl⟩
    · have small : ¬ a.p_i ≥ maxWord / 8 := huge
      rw [post, if_neg inside, if_neg small, if_pos rfl]
      exact ⟨rfl,rfl,rfl,rfl,expanded_count a inside k rfl⟩

end F_bump

namespace F_lookup

theorem proved : Claim := by
  intro a permit hv
  have size : a.p_c.f_width = a.p_c.f_bins.buf.size := hv.1.2
  refine ⟨0, init a permit, count a.p_c a.p_i, ?_, hv.1, rfl, rfl⟩
  by_cases inside : a.p_i < a.p_c.f_width
  · have index : a.p_i < a.p_c.f_bins.buf.size := by omega
    simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ret, count,
      inside, Heap.load_live hv.1.1.1.1.1 index]
  · simp [body, init, CL.seq, CL.get, CL.branch, CL.lt, CL.ret, CL.skip, CL.lit,
      count, inside]

end F_lookup

namespace F_destroy

theorem proved : Claim := by
  intro a permit hv
  have h : a.p_c.f_bins.ok := hv.1.1.1
  let k : Heap := ⟨a.p_c.f_bins.issued,a.p_c.f_bins.issued,Buf.zero 0,none,false⟩
  refine ⟨0, ⟨⟨⟨k,0⟩⟩,permit⟩, true, ?_, ⟨⟨Heap.empty_ok _,Nat.zero_le _⟩,rfl⟩,
    ⟨rfl,rfl,rfl,?_⟩,rfl,rfl⟩
  · by_cases empty : a.p_c.f_bins.buf.size = 0
    · simp [body, init, CL.seq, CL.assign, CL.lit, CL.ret, Heap.free, Heap.clear,
        h.1.1, h.1.2.1, empty, k, h.1.empty empty]
    · simp [body, init, CL.seq, CL.assign, CL.lit, CL.ret, Heap.free, Heap.clear,
        h.1.1, h.1.2.1, empty, k, h.1.live empty]
  · simp [count]

end F_destroy
