import Proofs.Upper.Linear.Project
import Mathlib.Data.Fintype.Sum

/-! Keeping the right side outside the kernel computation preserves
the coefficient one on its bit length in the joint terminal estimate. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

theorem read_units (A : J → I → ℤ) (x : I ⊕ J ⊕ J → ℕ) (j : J) :
    read (withUnits A j) x =
      read (A j) (fun i => x (.inl i)) +
        (-(x (.inr (.inl j)) : ℤ) + x (.inr (.inr j))) := by
  simp [read,Fintype.sum_sum_type,withUnits,ite_mul]

def liftReadings (A : J → I → ℤ) (x : I → ℕ) : I ⊕ J ⊕ J → ℕ :=
  Sum.elim x (Sum.elim (fun j => (read (A j) x).toNat) (fun j => (-read (A j) x).toNat))

theorem lift_kernel (A : J → I → ℤ) (x : I → ℕ) :
    Kernel (withUnits A) (liftReadings A x) := by
  intro j
  rw [read_units]
  change read (A j) x + (-((read (A j) x).toNat : ℤ) + ((-read (A j) x).toNat : ℤ)) = 0
  omega

omit [DecidableEq J] in
theorem lift_total (A : J → I → ℤ) (x : I → ℕ) :
    (∑ j : J ⊕ J, liftReadings A x (.inr j)) = ∑ j, (read (A j) x).natAbs := by
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Int.toNat_add_toNat_neg_eq_natAbs _

theorem affine_base_bound : AffineBaseBound := by
  intro I J _ _ _ δ A x h
  obtain ⟨r,hr,hs,he,hb⟩ := h.rays.project (Sum.inr (α := I) (β := J ⊕ J)) _
    (lift_kernel A x)
  rw [lift_total,Fintype.card_sum,Fintype.card_sum,← two_mul] at hb
  refine ⟨fun i => r (.inl i),fun i => hs _,fun j => ?_,fun i => hb _⟩
  have er := hr j
  have ex := lift_kernel A x j
  rw [read_units,he,he] at er
  rw [read_units] at ex
  exact add_right_cancel (er.trans ex.symm)

end VASS.Linear
