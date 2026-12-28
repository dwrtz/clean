namespace Pipeline
open CLean.Flow

def policy : List Rule := [⟨"compare",2,some "publish"⟩, ⟨"publish",1,none⟩]

theorem verified : rules calls "pipeline" policy = true := by decide +kernel

theorem ordered {body : Code} (fn : calls.lookup "pipeline" = some body)
    {xs ys : List String} {e : Exit} (run : Run body (xs ++ "publish" :: ys) e) :
    2 ≤ xs.count "compare" := by
  obtain ⟨b,h,ok⟩ := evidence verified
  have eq := Option.some.inj (h.symm.trans fn)
  subst b
  exact before (ok ⟨"compare",2,some "publish"⟩ (by simp [policy])) run

theorem delivered {body : Code} (fn : calls.lookup "pipeline" = some body)
    {xs : List String} {e : Exit} (run : Run body xs e)
    (normal : e = .normal ∨ e = .returned) : 1 ≤ xs.count "publish" := by
  obtain ⟨b,h,ok⟩ := evidence verified
  have eq := Option.some.inj (h.symm.trans fn)
  subst b
  exact completed (ok ⟨"publish",1,none⟩ (by simp [policy])) run normal

end Pipeline
