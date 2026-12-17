import Statements.Lattice
import Proofs.Upper.Minors.Relation
import Proofs.Upper.Linear.Read
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The adjugate applied to the discrepancy divided by the signed
determinant gives integer coordinates. No division is rounded. -/

namespace VASS.Linear.Lattice

open Matrix

variable {J : Type} {h δ W : ℕ} {B : J → Fin h → ℤ} {r : Fin h → J} {w : J → ℤ}

theorem cofactor_bound (hb : MinorBound B δ) (a b : Fin h) :
    ((square B r id).adjugate a b).natAbs ≤ δ := by
  cases h with
  | zero => exact Fin.elim0 a
  | succ n =>
    rw [adjugate_fin_succ_eq_det_submatrix,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    exact hb n (r ∘ b.succAbove) a.succAbove

def divided (B : J → Fin h → ℤ) (r : Fin h → J) (w : J → ℤ) (k : Fin h) :=
  w (r k) / (square B r id).det

def repair (B : J → Fin h → ℤ) (r : Fin h → J) (w : J → ℤ) :=
  (square B r id).adjugate *ᵥ divided B r w

theorem bounded (hb : MinorBound B δ)
    (hd : ∀ j, (modulus B r : ℤ) ∣ w j) (hw : ∀ j, (w j).natAbs ≤ W)
    (i : Fin h) : (repair B r w i).natAbs ≤ correctionSize h δ W (modulus B r) := by
  have he (k : Fin h) : (divided B r w k).natAbs ≤ W / modulus B r := by
    have ht : (square B r id).det ∣ w (r k) := Int.natAbs_dvd.mp (hd _)
    rw [divided,Int.natAbs_ediv,if_pos (.inr (.inr ht)),Nat.add_zero]
    exact Nat.div_le_div_right (hw _)
  have ha := sum_abs_le (M := δ * (W / modulus B r)) (fun k => (square B r id).adjugate i k * divided B r w k)
    Finset.univ (fun k => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (cofactor_bound (r := r) hb i k) (he k))
  rw [Finset.card_univ,Fintype.card_fin] at ha
  exact ha

theorem selected (hd : ∀ j, (modulus B r : ℤ) ∣ w j) (k : Fin h) :
    ∑ i, B (r k) i * repair B r w i = w (r k) := by
  change ((square B r id) *ᵥ repair B r w) k = _
  rw [repair,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
  exact Int.mul_ediv_cancel' (Int.natAbs_dvd.mp (hd _))

end VASS.Linear.Lattice
