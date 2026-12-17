import Statements.MixedProjection
import Proofs.Upper.MiddleList.Span
import Proofs.Upper.SlotRule.Sign
import Proofs.Upper.RankDefect.Subgraph
import Proofs.Upper.LineBound.Support

/-! A cancelling pair on the word belongs to one actual component
visit. The entire visit is supported, and the conflicting row has
both signs on simple cycles in that component. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F I D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {i j : Fin d} {A' J Z : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Outer

theorem Cancels.both (hc : Cancels G D) : ∃ i ∈ D, BothSigns G i := by
  obtain ⟨p,u,v,hu,hv,hr,hn⟩ := hc
  unfold Restores at hn
  push Not at hn
  obtain ⟨i,hi,hne⟩ := hn
  refine ⟨i,hi,?_⟩
  have h := hr i hi
  rw [effect_append] at h
  by_contra hh
  obtain ⟨a,ha,hc⟩ := sign_choice hh
  have h₁ := hc.closed hu
  have h₂ := hc.closed hv
  rcases ha with rfl|rfl
  · rw [Ordinary.cost,Eliminate.pair_unit] at h₁ h₂
    omega
  have neg (t : List (Arc d)) : Ordinary.cost (-Eliminate.unit i) t = -effect t i := by
    simp [Ordinary.cost,pairing,Eliminate.unit,ite_mul]
  rw [neg] at h₁ h₂
  omega

theorem Cancels.visit (hc : Cancels G D) (hr : ComponentRoute G x w y js bs)
    (hg : G ⊆ w) : ∃ J ∈ js, Cancels J.graph D := by
  obtain ⟨p,u,v,hu,hv,ht,hn⟩ := hc
  cases u with
  | nil => exact (hn (by simp [Restores])).elim
  | cons e u =>
    obtain ⟨rfl,he,hw⟩ := Walk.cons_iff.mp hu
    have he' : e ∉ bs := fun h => hr.separates _ h ⟨_,hw⟩
    obtain ⟨J,hj,he⟩ := find_visit hr.itinerary (hg he) he'
    have hs := hr.slots J hj
    have h := hs.run.subset he
    exact ⟨J,hj,e.src,_,_,internal_cycle hs h hu,internal_cycle hs h hv,ht,hn⟩

theorem visit_run (ht : Itinerary js bs x w y) (hslots : ∀ J ∈ js, Slot G J)
    (hb : bs ⊆ G) (hj : J ∈ js) :
    ∃ u v, w = (u++J.word)++v ∧ Run G x u J.start ∧ Run G J.finish v y := by
  induction ht with
  | last =>
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨[],[],by simp,.nil _,.nil _⟩
  | @step Z js bs e x w y hf ht ih =>
    have hs : ∀ A ∈ js, Slot G A := fun _ h => hslots _ (List.mem_cons_of_mem _ h)
    obtain ⟨he,hb⟩ := List.cons_subset.mp hb
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨[],e::w,by simp,.nil _,.cons he hf (ht.run (fun _ h => (hs _ h).word) hb)⟩
    obtain ⟨u,v,hw,hu,hv⟩ := ih hs hb hj
    refine ⟨Z.word ++ e::u,v,?_,(hslots Z List.mem_cons_self).word.append (.cons he hf hu),hv⟩
    simp [hw]

theorem visit_bound (hu : Run G x u J.start) (hs : J.graph ⊆ G)
    (hb : Limited G x ((u++J.word)++v) i B) : Limited J.graph J.start J.word i B := by
  intro a b z he hr
  exact hb (u++a) (b++v) z (by simp [he]) (hu.append (hr.mono hs))

theorem visit_paid (hs : Slot G J) (hw : J.graph ⊆ J.word) : Paid J := by
  intro j hj
  have h : Silent J.graph j := hj
  exact ⟨Line.supported_floor hs.run hw h,
    Line.supported_floor hs.run.reverse (back_subset hw) h.reverse⟩

end Outer
end VASS.Ordinary.Raw.Terminal
