import Statements.FixedInput
import Proofs.Upper.Unscanned.Setup

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Finset

variable {d D p q L M B X : ℕ} {G w u v : List (Arc d)} {x y : Config d}
    {J U : Finset (Fin d)} {f : Fin d → ℕ}

theorem fixed_legal {o a : Stocking d}
    (hv : BoundUpdates G L) (hu : u ⊆ G) (h₁ : u.length ≤ B+B)
    (hl : Legal J (fun i => o i) u) (ha : ∀ i ∈ J, fixedFloor B L o i ≤ a i) :
    Legal J (fun i => a i) u := by
  rintro v w rfl i hi
  have hm := ha i hi
  unfold fixedFloor at hm
  have := hl v w rfl i hi
  have he := (effect_bound (List.append_subset.mp hu).1 i L (fun _ e => hv _ e i)).trans
    (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans
      (show v.length+w.length ≤ B+B by simpa using h₁)))
  dsimp only at this ⊢
  omega

theorem fixed_choice : FixedChoice := by
  intro d G J x w u L B D hv h U X hu hx
  rcases h.decide U X hu hx with hp|⟨g,hg,hl⟩
  · exact .inl hp
  refine .inr ⟨g,hg,h.mod,fun i => ?_,fun y hy => ?_⟩
  · rw [gainColumn,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ ((effect_bound hg.gain.subset i L (fun _ e => hv _ e i)).trans
      (Nat.mul_le_mul_right _ hg.second))
  · have hl' : Legal U (fun i => x.stock i) u :=
      fun _ _ e i hi => h.legal _ _ e i (hu hi)
    have hgg : Walk G x.pc g x.pc := hg.gain
    have h₂ : g.length ≤ B := hg.second
    have hc := fixed_legal (a := y) (J := U) hv (h.path.append hgg).subset
      (by rw [List.length_append];exact Nat.add_le_add h.small h₂) (hl'.append hl)
      (fun i hi => hy i (hu hi))
    refine ⟨fixed_legal hv h.path.subset (h.small.trans (Nat.le_add_right _ _)) h.legal hy,?_⟩
    rintro a b rfl i hi
    have he := hc (u++a) b (List.append_assoc ..).symm i hi
    rw [effect_append,← add_assoc] at he
    exact he

end VASS.Ordinary.Raw.Terminal
