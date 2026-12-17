import Statements.Ordered
import Proofs.Upper.Dual.Cut

/-! Apply the equation multipliers to the frame. This constructs
one integer row per visit. -/

namespace VASS.Linear.Ordered

variable {J : Type} [Fintype J] {d s c M B : ℕ} {μ : J → ℤ} {F : Frame J d s}

def row (μ : J → ℤ) (A : J → Fin d → ℤ) (i : Fin d) := ∑ j, μ j * A j i

theorem row_bound (hm : ∀ j, (μ j).natAbs ≤ B) {A : J → Fin d → ℤ} (ha : Fits M A)
    (i : Fin d) : (row μ A i).natAbs ≤ priceSize (Fintype.card J) B M := by
  have h := sum_abs_le (M := B*M) (fun j => μ j*A j i) Finset.univ
    (fun j => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hm j) (ha j i))
  rw [Finset.card_univ] at h
  exact h

theorem row_value (μ : J → ℤ) (A : J → Fin d → ℤ) (z : Fin d → ℝ) :
    evaluate (row μ A) z = ∑ j, (μ j : ℝ)*evaluate (A j) z :=
  (sum_evaluate μ A z).symm

theorem row_jump (μ : J → ℤ) (F : Frame J d s) (k l : Fin s) :
    row μ (F l) - row μ (F k) = row μ (jump F k l) := by
  funext i
  simp only [Pi.sub_apply,row,jump,mul_sub,Finset.sum_sub_distrib]

theorem entry_jump (μ : J → ℤ) (F : Frame J d s) (k l : Fin s) (i : Fin d) :
    ((row μ (F l) i : ℝ) - (row μ (F k) i : ℝ)) =
      ∑ j, (μ j : ℝ)*(jump F k l j i : ℝ) := by
  rw [← Int.cast_sub]
  change (((row μ (F l) - row μ (F k)) i : ℤ) : ℝ) = _
  rw [row_jump,row,Int.cast_sum]
  simp only [Int.cast_mul]

theorem evaluate_lift (f b : Fin d → ℤ) : evaluate f (liftRow b) = (charge f b : ℝ) := by
  simp only [evaluate,liftRow,charge,Int.cast_sum,Int.cast_mul]

theorem evaluate_gain (P : Interval d s c) (k : Fin s) (f : Fin d → ℤ) :
    evaluate f (P.gain k) = ∑ a, P.copies k a * (charge f (P.column k a) : ℝ) := by
  simp only [evaluate,Interval.gain,charge,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end VASS.Linear.Ordered
