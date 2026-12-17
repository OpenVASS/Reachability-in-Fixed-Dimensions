import Proofs.Upper.EditDual.Boxes
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-! Cut, observation and maximum rows as a finite linear system. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}
    {c : ℝ} {L M : ℕ}
    {F B C : ℕ → I → ℝ} {Z : J → ℝ}

abbrev Row (I J : Type) (h : ℕ) := (I × Fin (h+1)) ⊕ J
abbrev Peak (I : Type) (h : ℕ) := (I × Fin h) ⊕ (I × Fin h)

def signed (h : ℕ) (v : U → Item I J) : Row I J h → U → ℝ
  | .inl (i,t), u =>
    (if (v u).time = t.val then (v u).input i else 0) -
    (if (v u).time+1 = t.val then (v u).output i else 0)
  | .inr j, u => -(v u).obs j

def peaks (h : ℕ) (v : U → Item I J) : Peak I h → U → ℝ
  | .inl (i,t), u => if (v u).time = t.val then (v u).input i else 0
  | .inr (i,t), u => if (v u).time = t.val then (v u).output i else 0

section
variable [Fintype U]

theorem at_seam (v : U → Item I J) (m : U → ℝ) (i : I) (t : Fin (h+1)) :
    signed h v (.inl (i,t)) ⬝ᵥ m = seam v m t i := by
  simp only [dotProduct,signed,seam,left,right,sub_mul,ite_mul,zero_mul,sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun u _ => by rw [mul_comm]
  by_cases ht : t.val = 0
  · simp [ht]
  rw [if_neg ht]
  exact sum_congr rfl fun u _ => by split_ifs <;> first | omega | ring

theorem at_net (v : U → Item I J) (m : U → ℝ) (j : J) :
    signed h v (.inr j) ⬝ᵥ m = -net v m j := by
  simp [dotProduct,signed,net,mul_comm,sum_neg_distrib]

theorem at_input (v : U → Item I J) (m : U → ℝ) (i : I) (t : Fin h) :
    peaks h v (.inl (i,t)) ⬝ᵥ m = left v m t i := by
  simp [dotProduct,peaks,left,mul_comm]

theorem at_output (v : U → Item I J) (m : U → ℝ) (i : I) (t : Fin h) :
    peaks h v (.inr (i,t)) ⬝ᵥ m = right v m t i := by
  simp [dotProduct,peaks,right,mul_comm]

theorem Capped.peaks_le (hc : Capped h v m c) (j : Peak I h) :
    peaks h v j ⬝ᵥ m ≤ c := by
  rcases j with ⟨i,t⟩ | ⟨i,t⟩
  · rw [at_input]
    exact (hc t t.isLt i).1
  rw [at_output]
  exact (hc t t.isLt i).2

theorem capped_of_rows (hc : ∀ j, peaks h v j ⬝ᵥ m ≤ c) : Capped h v m c := by
  intro t ht i
  exact ⟨(at_input v m i ⟨t,ht⟩).symm.le.trans (hc _),
    (at_output v m i ⟨t,ht⟩).symm.le.trans (hc _)⟩

variable [Fintype I] [Fintype J]

theorem sum_charge (h : ℕ) (v : U → Item I J) (m : U → ℝ) :
    (∑ i, |signed h v i ⬝ᵥ m|) = charge h v m := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,at_seam,at_net,abs_neg,charge]
  congr 1
  exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun t => |seam v m t i|) (h+1)

theorem Paid.extract (hp : Paid h K v) :
    ∃ (q : Row I J h → ℝ) (b : Peak I h → ℝ), (∀ i, |q i| ≤ K) ∧
      0 ≤ b ∧ (∑ j, b j) ≤ K ∧
      ∀ u, (v u).length ≤ (∑ i, q i * signed h v i u) + ∑ j, b j * peaks h v j u := by
  apply Boxes.prices (f := fun u => (v u).length)
  intro m hm c hc hcap
  rw [sum_charge,dotProduct_comm]
  exact hp m hm c hc (capped_of_rows hcap)

end

end VASS.Linear.Edit
