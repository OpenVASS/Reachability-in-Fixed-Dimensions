import Proofs.Upper.MovingPrices.Cost

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k l u : ℕ} {I J K O : Type}
  {A : Data} {m m' : Moment d I J K O}
  {z q : O → ℝ} {V : K → Frame I} {s : Finset O} {t : Term d I J} {T : O → I → ℤ}
  {b r f θ : ℝ} {i : O} {w : List (Arc d)}

def Data.shiftBound (A : Data) := Tree.treeCost A.width 1 A.space * A.width

variable [Fintype O]

theorem pull_le (ht : Fits 1 T) (ho : Fintype.card O ≤ p)
    (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) (j : I) : |pull T z j| ≤ p*r := by
  rw [pull,evaluate]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => r) ?_).trans ?_)
  · intro i _
    rw [abs_mul]
    have hb : |(T i j : ℝ)| ≤ 1 := by exact_mod_cast
      (show |T i j| ≤ (1:ℤ) by rw [← Int.natCast_natAbs];exact_mod_cast ht i j)
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (hz i)
  · rw [sum_const,card_univ,nsmul_eq_mul]
    gcongr

namespace Moment

variable [Fintype I] [Fintype K]

theorem change_pair (m : Moment d I J K O) (z : O → ℝ) :
    z ⬝ᵥ m.change =
      ∑ a, m.weight a * (pull (m.copy a) z ⬝ᵥ changeOf (m.term a)) := by
  simp only [change,flow,dotProduct,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  change _ = m.weight a * (pull (m.copy a) z ⬝ᵥ changeOf (m.term a))
  rw [pull_identity,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Valid.shift_error (hm : m.Valid A b) (hp : m.permits z)
    (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) (E : ℕ) :
    |z ⬝ᵥ m.change| ≤ A.shiftBound * r * m.wear E := by
  rw [change_pair,wear,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul,abs_of_nonneg (hm.count a),mul_left_comm _ (m.weight a)]
  apply mul_le_mul_of_nonneg_left _ (hm.count a)
  have ha : (m.frame a).annihilates (pull (m.copy a) z) :=
    fun j => (pull_apply ..).trans (hp a j)
  have he := frame_bound A.width A.space _ _ (changeOf (m.term a)) _
    hm.terms (hm.spaces a) ha (mul_nonneg (Nat.cast_nonneg _) hr) (pull_le (hm.copy a) hm.sites hr hz)
  rw [Data.shiftBound,Nat.cast_mul,mul_assoc _ _ r,Pricing.wear]
  refine he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) ?_) <;> positivity

theorem charge_error (m : Moment d I J K O) (hz : ∀ i, |z i| ≤ r) :
    |z ⬝ᵥ m.output - z ⬝ᵥ m.input - z ⬝ᵥ m.change| ≤ r * ∑ i, m.fault i := by
  rw [← dotProduct_sub,← dotProduct_sub,dotProduct,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)

end Moment

end VASS.Ordinary.Travel.Pricing
