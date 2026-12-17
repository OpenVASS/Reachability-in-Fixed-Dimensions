import Proofs.Upper.MixedPair.Native
import Proofs.Upper.OuterLayer.Separate

/-! Split only the visits below the threshold. The resulting list of labels has one entry per remaining visit. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d r b L K N P M U l n : ℕ} {F : Journey d} {H : Space d} {s : Chain d}
  {e : Entry} {j : Job d} {R : Journey d → Prop}

theorem expose_native (hs : Outer.LastReady r P N s) :
    ∃ q t, Outer.Exposes r N N q s t ∧
      ∀ z ∈ t.items, Outer.LastData z.visit (cycleSpace z.visit.graph) P N := by
  induction s with
  | visit W =>
    obtain ⟨hw,hr,hd⟩ := hs
    rcases hr.eq_or_lt with he | hl
    · refine ⟨_,_,Outer.Exposes.high ⟨W,false⟩ ⟨hw,he,local_bound hw⟩,?_⟩
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact hd he
    obtain ⟨t,ht⟩ := Outer.expose_low (P := N) hw hl
    refine ⟨_,t,ht,?_⟩
    have hn := ht.count
    rw [Chain.above,if_neg hl.not_ge] at hn
    rw [List.length_eq_zero_iff.mp hn]
    exact fun _ h => False.elim (List.not_mem_nil h)
  | bridge x y =>
    refine ⟨0,.low (.bridge x y),⟨⟨hs,rfl⟩,fun _ h => False.elim (List.not_mem_nil h),
      rfl,rfl,fun _ h => h,fun _ _ _ h => h,?_,rfl,rfl⟩,
      fun _ h => False.elim (List.not_mem_nil h)⟩
    simp [Tree.body,Chain.size]
  | join a b ih jh =>
    obtain ⟨_,_,ha,fa⟩ := ih hs.2.1
    obtain ⟨_,_,hb,fb⟩ := jh hs.2.2
    exact ⟨_,_,ha.join hb hs.1,fun z h =>
      (List.mem_append.mp h).elim (fa z) (fb z)⟩

noncomputable def label (z : Outer.Last d) : Job d :=
  ⟨z.visit,cycleSpace z.visit.graph,.last⟩

theorem relabel (t : Tree d (Outer.Last d)) (h : t.ReadyAt Outer.Last.visit r N) :
    ∃ u : Tree d (Job d), u.ReadyAt Job.visit r N ∧
      u.body Job.visit = t.body Outer.Last.visit ∧ u.items = t.items.map label := by
  induction t with
  | low a => exact ⟨.low a,h,rfl,rfl⟩
  | high z => exact ⟨.high (label z),True.intro,rfl,rfl⟩
  | join a b ih jh =>
    obtain ⟨u,hu,eu,fu⟩ := ih h.2.1
    obtain ⟨v,hv,ev,fv⟩ := jh h.2.2
    refine ⟨u.join v,⟨?_,hu,hv⟩,?_,?_⟩
    · rw [eu,ev]
      exact h.1
    · rw [Tree.body,Tree.body,eu,ev]
    · rw [Tree.items,Tree.items,List.map_append,fu,fv]

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
