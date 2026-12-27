namespace F_replace
theorem proved : Claim := by
  intro a permit hv
  have h : a.p_s.f_mem.ok := hv.1.1
  have x : a.p_x ≤ maxWord := hv.2
  have size : 1 ≤ maxWord / 8 := by decide
  cases permit with
  | false =>
    exact ⟨0, init a false, false, by
      simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, h.1.2.1, Heap.alloc, size],
      hv.1, by simp [init, post]⟩
  | true =>
    let b := (Buf.zero 1).put 0 a.p_x
    let k : Heap := ⟨a.p_s.f_mem.issued+1, a.p_s.f_mem.issued, b, none, false⟩
    refine ⟨0, ⟨⟨⟨k⟩, a.p_x⟩, true, true⟩, true, ?_, ?_, ?_⟩
    · by_cases z : a.p_s.f_mem.buf.size = 0
      · simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, CL.skip, CL.get,
              Heap.alloc, Heap.freshStore, Heap.free, Heap.install, h.1.1, h.1.2.1, size,
              z, k, b, h.1.empty z]
      · simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, CL.skip, CL.get,
              Heap.alloc, Heap.freshStore, Heap.free, Heap.install, h.1.1, h.1.2.1, size,
              z, k, b, h.1.live z]
    · exact ⟨Heap.installed_ok _ (Buf.ok_put (Buf.zero_ok size) 0 x) (Nat.zero_lt_succ 0), trivial⟩
    · simp [k, b, post]
end F_replace

namespace F_drop
theorem proved : Claim := by
  intro a permit hv
  have h : a.p_s.f_mem.ok := hv.1.1
  let k : Heap := ⟨a.p_s.f_mem.issued,a.p_s.f_mem.issued,Buf.zero 0,none,false⟩
  refine ⟨0, ⟨⟨⟨k⟩⟩, permit⟩, true, ?_, ⟨Heap.empty_ok _, trivial⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  by_cases z : a.p_s.f_mem.buf.size = 0
  · simp [body, init, CL.seq, CL.lit, CL.ret, Heap.free, Heap.clear,
          h.1.1, h.1.2.1, z, k, h.1.empty z]
  · simp [body, init, CL.seq, CL.lit, CL.ret, Heap.free, Heap.clear,
          h.1.1, h.1.2.1, z, k, h.1.live z]
end F_drop
