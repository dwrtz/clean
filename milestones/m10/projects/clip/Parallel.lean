namespace Project.Clip
open CL FJ F_clip_chunk

theorem validSlice {b : Buf} (ok : b.ok) {n base len : Nat} (size : b.size = n)
    (room : base + len ≤ n) : (slice b base len).ok := by
  obtain ⟨bytes,values⟩ := ok
  exact ⟨by change len ≤ maxWord / 8; omega,fun i hi => values (base+i)
          (by change i < len at hi; omega)⟩

theorem part_valid {a : Args} {d : Layout} (hv : valid a) (preA : pre a)
    (n : d.n = a.p_n) (j : Nat) (hj : j ≤ d.s) : valid (part a d j) ∧ pre (part a d j) := by
  have := d.range hj
  have room : d.lo j + d.len j ≤ a.p_n := by unfold Layout.len; omega
  have bound := hv.2.2.1
  exact ⟨⟨validSlice hv.1 preA.1 room,validSlice hv.2.1 preA.2 room,
    by change d.len j ≤ maxWord; omega,hv.2.2.2⟩,rfl,rfl⟩

theorem laws {a : Args} {d : Layout} (hv : valid a) (preA : pre a)
    (n : d.n = a.p_n) : (parallel a d).Laws := by
  refine ⟨preA.2.trans n.symm,?_,?_,?_,?_,rfl,fun _ _ h => hits_mono _ _ h,hits_le _ _⟩
  · intro j _
    simp [parallel,init,inv,part,hits,slice]
  · intro j u _ ok
    have h := ok.2.1
    exact ⟨ok.2.2.2.2.1,by simp [parallel,cond1,CL.lt,CL.get,h,part]⟩
  · intro j u hj ok active fuel
    obtain ⟨hvj,hpj⟩ := part_valid hv preA n j hj
    change inv (part a d j) u at ok
    change u.v_i < (part a d j).p_n at active
    have preU : pre u.a := by simp [pre,ok.1,ok.2.1,ok.2.2.2.1,hpj.1]
    have le : u.a.p_n ≤ maxWord := by rw [ok.2.1]; exact hvj.2.2.1
    have small : u.v_count ≤ u.v_i := by rw [ok.2.2.2.2.2.1]; exact hits_le _ _ _
    exact ⟨advance u,step_exact u fuel preU le (by rwa [ok.2.1]) small,
      advance_inv ok active,rfl,by simp [parallel,advance,ok.1,ok.2.2.1,part,slice,Layout.atIndex]⟩
  · intro j u hj ok done
    change inv (part a d j) u at ok
    change u.v_i = d.len j at done
    have out := ok.2.2.2.2.2.1
    have lo := (d.range hj).1
    have endpoint : d.lo j + d.len j = d.hi j := by unfold Layout.len; omega
    rw [done] at out
    change u.v_count = hits (fun i => a.p_src.data (d.lo j + i)) a.p_ceiling (d.len j) at out
    rw [hits_shift,endpoint] at out
    exact out

theorem combined {a : Args} {d : Layout} (hv : valid a) (hp : pre a) (n : d.n = a.p_n)
    (mem : Bool) (jobs : mem = false → d.s = 0) : ParallelPost a d mem := by
  let k := parallel a d
  have law : k.Laws := laws hv hp n
  refine ⟨law,?_,?_,?_⟩
  · intro j hj
    obtain ⟨v,h⟩ := part_valid hv hp n j hj
    obtain ⟨t,r,ok,run⟩ := exact_run _ v h
    exact ⟨v,h,t,r,by rw [run]; simp [part],ok⟩
  · obtain ⟨h,u,tr,closed⟩ := k.closable law mem jobs
    exact ⟨h,u,by rw [← n]; exact tr,closed⟩
  · intro h u r hist
    obtain ⟨pool,data,_⟩ := k.projects hist
    obtain ⟨ok,left⟩ := k.invariants law data
    refine ⟨life_safe _ _ _ pool,ok,left.trans n,?_,k.history_progress law jobs hist,
      fun _ child active => k.live_child hist child active,k.joined_total law hist,?_⟩
    · rw [← n]; exact k.event_bound law hist
    intro halt
    obtain ⟨done,joined,freed⟩ := k.history_closed hist halt
    obtain ⟨iterations,sz,values,sum,safe⟩ := k.correct law data done
    have res : k.total u d.s = hits a.p_src.data a.p_ceiling a.p_n :=
      sum.trans (congrArg (hits a.p_src.data a.p_ceiling) n)
    have dataOK (i : Nat) (hi : i < a.p_n) :
        u.memory.data i = min (a.p_src.data i) a.p_ceiling :=
      values i (by change i < d.n; rwa [n])
    refine ⟨iterations.trans n,joined,freed,⟨sz.trans n,dataOK,res⟩,
      fun j hj => Nat.le_trans (safe j hj) (Nat.le_of_eq n),?_⟩
    obtain ⟨t,y,postY,runY⟩ := exact_run a hv hp
    refine ⟨t,?_,fun x hx => (postY.2.2.2 x hx).trans (dataOK x hx).symm⟩
    have e : (parallel a d).total u d.s = y := res.trans postY.1.symm
    rw [runY,if_pos (Nat.lt_succ_self _),e]

theorem proved : Certificate := by
  intro a asked alloc permit hv hp _
  split
  next hn => exact combined hv hp rfl _ (plan_spec a.p_n asked alloc permit).2.1
  next zero =>
    have e : a.p_n = 0 := by omega
    obtain ⟨t,r,ok,run⟩ := exact_run a hv hp
    have zr : r = 0 := by simpa [e,hits] using ok.1
    subst r
    exact ⟨by simp [plan,hasJobs,width,e],by simp [hasJobs,width,e],
      ⟨hp.2,fun i hi => by omega,by simp [hits,e]⟩,t,by rw [run,if_pos (by omega)],ok⟩

end Project.Clip
