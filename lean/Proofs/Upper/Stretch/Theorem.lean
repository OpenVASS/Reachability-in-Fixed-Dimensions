import Proofs.Upper.Stretch.Matrix

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear
open scoped Classical
noncomputable section

variable {d M R N D E : ℕ} {x y : Stocking d} {s t : Chain d} {A B : Model d}

namespace Stretch

theorem build (h : Bare s M R N A) (hd : Period M R D s.first) (he : Period M R E s.last) :
    Stretch s M R N D E (pad A M D E) := by
  refine ⟨?_,?_,fits h hd he,small h hd he,h.first,h.last,?_⟩
  · change Fintype.card (A.X ⊕ Bool × Fin d) ≤ _
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact Nat.add_le_add_right h.cols _
  · change Fintype.card (A.R ⊕ Bool × Fin d) ≤ _
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans h.rows) _
  intro v hv hb
  change ∀ j, read (augment A D E j) v =
    read (augment A D E j) (Sum.elim A.old (aux A M D E)) at hv
  refine ⟨?_,?_,h.restore (v ∘ Sum.inl) ?_ (fun i => hb (.inl i))⟩
  · rw [← h.first]
    apply permit (z := fun i => v (.inr (false,i)))
    intro i
    have hh := hv (.inr (false,i))
    rw [outer,outer] at hh
    exact hh
  · rw [← h.last]
    apply permit (z := fun i => v (.inr (true,i)))
    intro i
    have hh := hv (.inr (true,i))
    rw [outer,outer] at hh
    exact hh
  · intro j
    have hh := hv (.inl j)
    rw [inner,inner] at hh
    exact hh

theorem size (h : d ≤ M) (hs : s.size ≤ M) : 5*M*s.size+2*d ≤ Panel.room M := by
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ h)).trans
  apply le_trans _ Panel.reserve
  nlinarith

theorem bound : R+(2*M+2) ≤ R+Panel.room M := by
  exact Nat.add_le_add_left ((show 2*M+2 ≤ 8*(M+1)^2 by nlinarith).trans Panel.reserve) R

end Stretch

theorem stretch_rule : StretchRule := by
  intro d s M R N D E hd hn h hD hE
  obtain ⟨A,ha⟩ := Stretch.bare hd hn h
  exact ⟨_,Stretch.build ha hD hE⟩

end
end VASS.Ordinary.Raw.Terminal
