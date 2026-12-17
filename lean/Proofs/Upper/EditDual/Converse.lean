import Proofs.Upper.EditDual.Ordered

/-! The converse from ordered rates to the original maximum charge.
The allowance is spent only on inputs, and telescopes on each site. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}
    {c : ℝ} {L M : ℕ}
    {F B C : ℕ → I → ℝ} {Z : J → ℝ}
    {A : Row I J h → ℝ} {W : Peak I h → ℝ}

def Rates.original (p : Rates I J) (t : ℕ) := p.cut t - p.offset (t-1)

def Rates.spend (p : Rates I J) (t : ℕ) := p.offset (t-1) - p.offset t

theorem Rates.Box.original (hp : p.Box T K) (r : Row I J h) :
    |coord h p.original p.extra r| ≤ 4*K := by
  rcases r with ⟨i,t⟩|j
  · simp only [coord,Rates.original,Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (hp.cut _ _) (hp.offset _ _)).trans (by linarith))
  exact (hp.extra j).trans (by linarith [Nat.cast_nonneg (α := ℝ) K])

theorem Rates.Box.spend (hp : p.Box T K) (r : Peak I h) :
    0 ≤ allowance h p.spend 0 r := by
  rcases r with ⟨i,t⟩|⟨i,t⟩
  · exact sub_nonneg.mpr (hp.decreasing (Nat.sub_le t.val 1) i)
  exact le_rfl

theorem Rates.Box.total_spend [Fintype I] (hp : p.Box T K) :
    (∑ r, allowance h p.spend 0 r) ≤ 4*K*Fintype.card I := by
  rw [sum_allowance]
  calc
    _ ≤ ∑ _i : I, (4:ℝ)*K := sum_le_sum fun i _ => by
      have e := sum_range_sub' (fun t => p.offset (t-1) i) h
      simp only [Nat.add_sub_cancel,Nat.zero_sub] at e
      simp only [running,Rates.spend,Pi.sub_apply,Pi.zero_apply,add_zero,e]
      exact (le_abs_self _).trans ((abs_sub _ _).trans
        ((add_le_add (hp.offset _ _) (hp.offset _ _)).trans (by linarith)))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

variable [Fintype I] [Fintype J]

theorem Rates.restore (p : Rates I J) (e : Item I J) :
    p.value e = offer p.original p.spend 0 p.extra e := by
  have he : p.original e.time + p.spend e.time = p.cut e.time - p.offset e.time := by
    ext i
    simp only [original,spend,Pi.add_apply,Pi.sub_apply]
    ring
  rw [offer,he]
  simp only [value,reward,Pi.zero_apply,sub_zero,original,Nat.add_sub_cancel]

variable [Fintype U]

theorem Rates.Box.total (hp : p.Box T K) (ht : ∀ u, (v u).time < h)
    (hc : 0 ≤ c) (hy : Capped h v m c) :
    (∑ u, m u * p.value (v u)) ≤ (4*K)*(charge h v m + Fintype.card I * c) := by
  simp_rw [Rates.restore]
  rw [Edit.total ht,mul_add,← sum_charge]
  refine add_le_add ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hp.original i) (abs_nonneg _)))
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp.total_spend (h := h)) hc)
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy.peaks_le j) (hp.spend j)

end VASS.Linear.Edit
