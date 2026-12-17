import Proofs.Upper.FaceBound.Affine
import Proofs.Upper.Geometry.Facet

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Fin d → ℕ}

variable {J : Type} {A : J → Price d} {δ E M B : ℕ} {i : Fin d}

theorem different_walls (h : wall H f ≠ wall H g) : Active H (g - f) := by
  by_contra! he
  apply h
  ext v
  rw [mem_wall,mem_wall]
  apply and_congr_right
  intro hv
  have ht : evaluate (g-f) v = 0 := by
    by_contra hne;exact he ⟨v,hv,hne⟩
  rw [Visits.eval_diff,sub_eq_zero] at ht
  rw [ht]

theorem price_sub (g f : Price d) (x : Fin d → ℕ) :
    read (g-f) x = read g x - read f x := by
  simp [read,sub_mul,Finset.sum_sub_distrib]

theorem seam_estimate : SeamEstimate := by
  intro J _ d A H f g M E B hd hm ha ho he hf hg
  obtain ⟨v,hv,hn⟩ := different_walls he
  have hp : Above H (g-f) := by
    intro x hx
    rw [Visits.eval_diff,sub_nonneg]
    exact ho x hx
  obtain ⟨i,hi,hi'⟩ := weak_coordinate (.inl hp) hv hn
  have hb : PriceBound (g-f) (B+B) :=
    fun j => (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hg j) (hf j))
  refine ⟨i,⟨v,hv,hi'⟩,fun x hx h₁ h₂ =>
    face_estimate A H (g-f) M E (B+B) x hd hm ha (.inl hp) hb hx ?_ i hi⟩
  rw [price_sub]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add h₂ h₁)

end VASS.Linear.Grouping
