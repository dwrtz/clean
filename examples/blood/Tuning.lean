namespace CLean.Tuning

/-- CLean reads these C entry points as source data. Each one must
    set exactly one allowed plan, then include the pinned native wrapper. -/
def wrapper (macroName program : String) (n : Nat) : String :=
  "#define " ++ macroName ++ " " ++ toString n ++ "\n#include \"" ++ program ++ ".c\"\n"

def candidates : List (String × String) :=
  [(g0,j0), (g1,j1), (g2,j2), (g3,j3)]

theorem family : candidates = [0,1,2,3].map (fun n =>
    (wrapper "CGREP_PLAN" "cgrep" n, wrapper "CJQ_PLAN" "cjq" n)) := by
  decide +kernel

theorem allowed (g j : String) (h : (g,j) ∈ candidates) :
    ∃ n : Nat, n ≤ 3 ∧ g = wrapper "CGREP_PLAN" "cgrep" n ∧
        j = wrapper "CJQ_PLAN" "cjq" n := by
  rw [family, List.mem_map] at h
  obtain ⟨n, nm, eq⟩ := h
  simp only [Prod.mk.injEq] at eq
  exact ⟨n, by simp at nm; omega, eq.1.symm, eq.2.symm⟩

theorem refined : [j4,j5,j6,j7] = [4,5,6,7].map (wrapper "CJQ_PLAN" "cjq") := by
  decide +kernel

end CLean.Tuning
