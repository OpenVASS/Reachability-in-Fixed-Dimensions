import Proofs.Upper.OuterLayer.Build
import Proofs.Upper.SplitVisit.Theorem
import Proofs.Upper.FrameStore.Project

/-! Retain a framed visit only when its actual rank reaches the last rank.
All other visits split into ordinary components. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d L K P M r n h : ℕ} {H : Space d} {F Z : Journey d}
  {s t : Chain d} {u v : Mixed.Tree d (Last d)}
  {G : List (Arc d)} {x y : Config d} {A : Middle d} {C : Finset (Stock d)}

theorem expose_low (hw : Used Z K) (hr : cycleRank Z.graph < r) :
    ∃ u, Exposes r P K 0 (.visit Z) u := by
  obtain ⟨s,hs,hp,hn⟩ := Chain.split_visit _ _ _ _ _ hw.run hw.length hw.updates
  refine ⟨.low s,⟨hs,hp.rank r hr⟩,fun _ h => False.elim (List.not_mem_nil h),
    hp.first,hp.last,?_,hp.project,?_,?_,rfl⟩
  · intro i hi
    apply hp.rank
    rw [Chain.above] at hi
    split at hi <;> omega
  · rw [Tree.body,Chain.size,one_mul]
    exact hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw.length) 1)
  · simp [Tree.items,Chain.above,hr.not_ge]

theorem expose_frame (hf : Framed Z H K) (he : dimension H = r) :
    ∃ u, Exposes r P K 0 (.visit Z) u := by
  by_cases h : cycleSpace Z.graph = H
  · subst H
    exact ⟨_,Exposes.high ⟨Z,true⟩ ⟨hf.used,he,hf⟩⟩
  have hl : cycleRank Z.graph < dimension H := dim_lt (lt_of_le_of_ne hf.space h)
  exact expose_low hf.used (hl.trans_eq he)

theorem Ready.expose (hs : Ready H K s) (hr : dimension H = r+1) :
    ∃ u, Exposes r P K 0 s u := by
  induction s with
  | visit Z =>
    rcases hs with ⟨hu,_,hl|⟨V,_,hd,hf⟩⟩
    · exact expose_low hu (by omega)
    · exact expose_frame hf (by omega)
  | bridge x y =>
    refine ⟨.low (.bridge x y),⟨hs,rfl⟩,fun _ h => False.elim (List.not_mem_nil h),
      rfl,rfl,fun _ h => h,fun _ _ _ h => h,?_,rfl,rfl⟩
    simp [Tree.body,Chain.size]
  | join s t ih jh =>
    obtain ⟨u,hu⟩ := ih hs.2.1
    obtain ⟨v,hv⟩ := jh hs.2.2
    exact ⟨_,hu.join hv hs.1⟩

theorem Replacement.layer (hs : Replacement G x y H K n h s) (hr : dimension H = r+1) :
    ∃ u, Layer G x y r P K n h 0 u := by
  obtain ⟨u,hu⟩ := hs.ready.expose (P := P) hr
  have he := hs.high
  rw [hr,Nat.add_sub_cancel] at he
  exact ⟨_,hu.finish hs.represents hs.leaves he⟩

end VASS.Ordinary.Raw.Terminal.Outer
