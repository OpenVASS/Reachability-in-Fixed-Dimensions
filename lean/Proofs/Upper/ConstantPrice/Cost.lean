import Proofs.Upper.ConstantPrice.Shared

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k : ℕ} {I J K O : Type}
  {S : Setup} {t : K → Term d I J} {F U : K → Frame I}
  {c : K → Finset O} {T : K → O → I → ℤ} {ρ q : O → ℝ} {x : K → ℝ}
  {θ b : ℝ} {a : K} {w : List (Arc d)}

variable [Fintype I] [Fintype K]

def maps (t : K → Term d I J) (T : K → O → I → ℤ) :=
  fun a => through (t a) (T a)

def spaces (t : K → Term d I J) (F : K → Frame I) :=
  fun a => through (t a) (F a).eqs

omit [Fintype K] in
theorem deviations_eq (t : K → Term d I J) (F : K → Frame I) (a : K) :
    deviations t (spaces t F) a = (F a).error (changeOf (t a)) := by
  rw [deviations,Rays.cast_normI,Frame.error]
  exact sum_congr rfl fun i _ => congrArg abs (through_real ..)

omit [Fintype K] in
theorem wear_nonneg (t : Term d I J) (F : Frame I) (E : ℕ) :
    0 ≤ wear t F E :=
  add_nonneg (F.error_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

variable [Fintype O]

theorem bill_nonneg (t : K → Term d I J) (F : K → Frame I)
    (T : K → O → I → ℤ) (E : ℕ) (hx : 0 ≤ x) : 0 ≤ bill t F T E x :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun a _ => mul_nonneg (hx a) (wear_nonneg ..))

theorem imbalance_eq (t : K → Term d I J) (T : K → O → I → ℤ) (x : K → ℝ) :
    imbalance (column t (maps t T)) x = ∑ i, |flow t T x i| := by
  apply sum_congr rfl
  intro i _
  congr 1
  exact sum_congr rfl fun a _ => by
    rw [column,maps,through_real,mul_comm]
    rfl

theorem charge_eq (t : K → Term d I J) (T : K → O → I → ℤ) (F : K → Frame I)
    (x : K → ℝ) (hE : 1 ≤ E) :
    E * (imbalance (column t (maps t T)) x + x ⬝ᵥ deviations t (spaces t F)) +
      x ⬝ᵥ lengths t = E * bill t F T E x := by
  have he : (E : ℝ) ≠ 0 := by positivity
  rw [bill,imbalance_eq,mul_add,mul_add,add_assoc]
  congr 1
  rw [dotProduct,dotProduct,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [deviations_eq,wear,lengths]
  field_simp

theorem estimate (he : TreeEstimate t (maps t T) (spaces t F) (spaces t U) S.coeff E θ x)
    (p L : ℕ) (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hE : 1 ≤ E) :
    θ * (∑ a, x a * (U a).error (changeOf (t a))) ≤
      2 * ((∑ a, x a * costs t a) + constant p L S * θ * bill t F T E x) := by
  rw [TreeEstimate,charge_eq t T F x hE] at he
  have hc : (priceWeight S.coeff : ℝ) ≤ constant p L S :=
    Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [dotProduct,dotProduct] at he
  simp only [deviations_eq] at he
  have hn : (0 : ℝ) < E := by positivity
  apply le_of_mul_le_mul_left _ hn
  have hi := mul_le_mul_of_nonneg_right hc (mul_nonneg hθ
    (mul_nonneg hn.le (bill_nonneg t F T E hx)))
  linarith only [hi,he]

end VASS.Ordinary.Travel.Pricing
