namespace F_replace

theorem proved : Claim := by
  intro a permit hv
  obtain ⟨ha, hb⟩ := hv.1.1
  have x : a.p_x ≤ maxWord := hv.2
  have size : 1 ≤ maxWord / 8 := by decide
  cases p : permit 0 with
  | false =>
    refine ⟨0, init a permit, false, ?_, hv.1, ?_⟩
    · simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, Heap.alloc, ha.1.2.1, p, size]
    · simp [post, init, p]
  | true =>
    cases q : permit 1 with
    | false =>
      refine ⟨0, ⟨cancelled a, permit, true, false⟩, false, ?_, ⟨⟨ha, hb⟩, trivial⟩, ?_⟩
      · simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, CL.skip, Heap.alloc,
              ha.1.2.1, hb.1.2.1, p, q, size, Heap.discard_pending ha.1.2.1, cancelled]
      · simp [post, p, q, cancelled, Obj.issued, Obj.released, Nat.add_assoc]
    | true =>
      have data := Buf.ok_put (Buf.zero_ok size) 0 x
      refine ⟨0, ⟨replaced a, permit, true, true⟩, true, ?_, ?_, ?_⟩
      · cases left : a.p_s.f_a.buf.size <;> cases right : a.p_s.f_b.buf.size <;>
          simp [body, init, CL.seq, CL.lit, CL.ret, CL.branch, CL.skip, CL.get,
                Heap.alloc, Heap.freshStore, Heap.free, Heap.install, ha.1.1, hb.1.1,
                ha.1.2.1, hb.1.2.1, size, p, q, replaced, fresh,
                ha.1.count, hb.1.count, left, right]
      · exact ⟨⟨Heap.installed_ok _ data (Nat.zero_lt_succ 0),
                 Heap.installed_ok _ data (Nat.zero_lt_succ 0)⟩, trivial⟩
      · simp [post, p, q, replaced, fresh, Obj.issued, Obj.released]
        omega
end F_replace

namespace F_drop

theorem proved : Claim := by
  intro a permit hv
  obtain ⟨ha, hb⟩ := hv.1.1
  refine ⟨0, init (dropped a) permit, true, ?_, ?_, ?_, ?_⟩
  · cases left : a.p_s.f_a.buf.size <;> cases right : a.p_s.f_b.buf.size <;>
      simp [body, init, CL.seq, CL.lit, CL.ret, Heap.free, Heap.clear, ha.1.1, hb.1.1,
            ha.1.2.1, hb.1.2.1, dropped, cleared, ha.1.count, hb.1.count, left, right]
  · exact ⟨⟨Heap.empty_ok _, Heap.empty_ok _⟩, trivial⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

end F_drop
