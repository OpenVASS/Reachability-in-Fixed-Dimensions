import Proofs.Upper.Lineup.Restore
import Proofs.Upper.Family.Large

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered

noncomputable section

variable {d h l r c M N P R W S Q T D : ℕ}

namespace Lineup

variable {L : Lineup d h}

open scoped Classical

variable {B : Parts d h} {n : (i : Fin h) → Fin (L.len i) → Fin (L.width i) → ℝ}
  {z : (i : Fin h) → Fin (L.len i+1) → Stock d} {E : Fin h → ℝ}

variable (ha : L.Packed B c M R N W S Q T)
include ha

theorem Packed.mark_cost : (L.assemble B).exterior R (Panel.room M) ≤ (markLimit M R : ℝ) := by
  let A := L.assemble B
  have he := ha.size.extent
  change A.system.extent ≤ volume M at he
  have h₁ : Fintype.card A.X ≤ volume M := by unfold Family.extent at he; omega
  have h₂ : Fintype.card A.Rows ≤ volume M := by unfold Family.extent at he; omega
  have h₃ : Fintype.card A.Marks ≤ volume M := by unfold Family.extent at he; omega
  rw [Assembly.exterior,Family.exteriorBound,markLimit]
  conv_rhs => rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.mul_le_mul h₂ (Family.dual_le h₁ h₂ h₃))) (Nat.cast_nonneg _)

theorem Packed.low_mark (i : Fin h) (b : Bool) (j : Fin d)
    (hj : j ∈ ((L.assemble B).side i b).mark)
    (hc : ((L.assemble B).original ((L.assemble B).port i b j) : ℝ) ≤
      (L.assemble B).exterior R (Panel.room M)) : L.LowMark M R := by
  refine ⟨i,b,j,?_,?_⟩
  · rw [← (ha.high i).mark]
    exact hj
  · rw [← ha.original]
    exact Nat.cast_le.mp (hc.trans ha.mark_cost)

theorem Packed.prices (hz : ∀ i, (L.panel i).Shadow (n i) (z i) (E i)) (i : Fin h)
    (hp : (L.assemble B).system.prices n z (Assembly.rhs R (Panel.room M)) E
      (Assembly.coeff (Panel.room M)) i) : L.Prices M R n z E := by
  obtain ⟨rows,hr⟩ := hp
  refine ⟨i,rows,?_⟩
  have he : 2*(L.assemble B).system.extent ≤ 2*volume M :=
    Nat.mul_le_mul_left _ ha.size.extent
  have hv := (hz i).error
  have hh : 0 ≤ (Assembly.rhs R (Panel.room M) : ℝ) + E i := add_nonneg (Nat.cast_nonneg _) hv
  have hw : 0 ≤ Visits.allowance d (L.len i) (Assembly.coeff (Panel.room M))
      ((Assembly.rhs R (Panel.room M) : ℝ) + E i) :=
    add_nonneg hh (mul_nonneg (Nat.cast_nonneg _) hh)
  exact Family.report_large he he he hh hw hr

end Lineup
end
end VASS.Ordinary.Raw.Terminal
