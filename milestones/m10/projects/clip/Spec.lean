namespace F_clip_chunk

-- The mathematical reduction counts strict exceedances in the input prefix.
def hits (src : Nat → Nat) (ceiling : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits src ceiling i + if src i > ceiling then 1 else 0

def pre (a : Args) : Prop := a.p_src.size = a.p_n ∧ a.p_dst.size = a.p_n

def post (a t : Args) (r : Nat) : Prop :=
  r = hits a.p_src.data a.p_ceiling a.p_n ∧ t.p_src = a.p_src ∧
  t.p_dst.size = a.p_n ∧ ∀ i, i < a.p_n → t.p_dst.data i = min (a.p_src.data i) a.p_ceiling

theorem witness : ∃ a : Args, valid a ∧ pre a := by
  refine ⟨⟨⟨2, fun _ => 7⟩, ⟨2, fun _ => 0⟩, 2, 4⟩, ?_⟩
  simp [valid, pre, CL.Buf.ok, maxWord]

end F_clip_chunk
