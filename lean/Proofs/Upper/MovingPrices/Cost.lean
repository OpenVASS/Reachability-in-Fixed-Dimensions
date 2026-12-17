import Proofs.Upper.MovingPrices.Valid

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k l u : ℕ} {I J K O : Type}
  {A : Data} {m m' : Moment d I J K O}
  {z q : O → ℝ} {V : K → Frame I} {s : Finset O} {t : Term d I J} {T : O → I → ℤ}
  {b r f θ : ℝ} {i : O} {w : List (Arc d)}

namespace Moment

variable [Fintype I] [Fintype O]
variable [Fintype K]

theorem cost_move (m : Moment d I J K O) (z : O → ℝ) :
    (m.move z).cost = m.cost + z ⬝ᵥ m.change := by
  have h (a) : costs (m.move z).term a =
      costs m.term a + ∑ i, z i * evaluate (m.copy a i) (changeOf (m.term a)) := by
    change ((m.term a).price + pull (m.copy a) z) ⬝ᵥ changeOf (m.term a) +
        (↑(1:ℕ):ℝ)*(m.term a).offset =
      (m.term a).price ⬝ᵥ changeOf (m.term a) + (↑(1:ℕ):ℝ)*(m.term a).offset + _
    rw [add_dotProduct,pull_identity,add_right_comm]
  simp only [cost,h]
  simp only [move,mul_add,sum_add_distrib,change,dotProduct,flow,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype O] in
theorem cost_scale (m : Moment d I J K O) (r : ℝ) :
    (m.scale r).cost = r*m.cost := by
  simp only [cost,costs,scale,Term.gain,value,smul_dotProduct,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype O] in
theorem change_reverse (m : Moment d I J K O) (i : O) :
    m.reverse.change i = -m.change i := by
  simp [change,reverse,flow,Rays.evaluate_neg]

omit [Fintype O] in
theorem fault_reverse (m : Moment d I J K O) (i : O) :
    m.reverse.fault i = m.fault i := by
  rw [fault,fault,change_reverse]
  simp only [reverse]
  rw [show m.input i - m.output i - -m.change i =
    -(m.output i - m.input i - m.change i) from by ring,abs_neg]

theorem load_reverse (m : Moment d I J K O) (E : ℕ) :
    m.reverse.load E = m.load E := by
  simp only [load,fault_reverse]
  rfl

omit [Fintype O] in
theorem fault_drop [DecidableEq O] (m : Moment d I J K O) (s : Finset O)
    (z : O → ℝ) (i : O) : (m.drop s z).fault i = if i ∈ s then 0 else m.fault i := by
  by_cases hi : i ∈ s <;> simp [fault,change,flow,drop,hi,evaluate]

theorem load_drop [DecidableEq O] (m : Moment d I J K O) (s : Finset O)
    (z : O → ℝ) (E : ℕ) : (m.drop s z).load E ≤ m.load E := by
  refine add_le_add (sum_le_sum fun i _ => ?_) le_rfl
  rw [fault_drop]
  split
  · exact abs_nonneg _
  · exact le_rfl

omit [Fintype O] in
theorem wear_nonneg (h : 0 ≤ m.weight) (E : ℕ) : 0 ≤ m.wear E :=
  sum_nonneg fun a _ => mul_nonneg (h a) (Pricing.wear_nonneg ..)

theorem load_nonneg (h : 0 ≤ m.weight) (E : ℕ) : 0 ≤ m.load E :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (wear_nonneg h E)

end Moment

end VASS.Ordinary.Travel.Pricing
