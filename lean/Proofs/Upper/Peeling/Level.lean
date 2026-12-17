import Proofs.Upper.Exchange.Theorem
import Statements.Peeling
import Mathlib.Algebra.BigOperators.Fin

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j a b p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet}

def level (z : ℕ → ℕ) (i : Fin N) (k : ℕ) := decide (i.val < z k)

theorem mass (hz : z k ≤ N) : ∑ i : Fin N, (level z i k).toNat = z k := by
  let f := fun i : ℕ => if i < z k then 1 else 0
  have he : ∑ i : Fin N, (level z i k).toNat = ∑ i ∈ range N, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val < z k <;> simp [f,level,h]
  have hr : (range N).filter (fun i => i < z k) = range (z k) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]
  unfold f
  rw [← sum_filter,hr]
  simp

theorem falls (hs : d k = -1 ∨ d k = 0 ∨ d k = 1)
    (hz : ∃ v : ℤ, z k = min N v.toNat ∧
      z (k+1) = min N (v+(m k : ℤ)*d k).toNat) (i : Fin N)
    (he : level z i (k+1) ≠ level z i k) :
    value (level z i) (k+1) = value (level z i) k + d k := by
  obtain ⟨v,h₁,h₂⟩ := hz
  unfold value
  by_cases h₀ : i.val < z k <;> by_cases h : i.val < z (k+1) <;>
    simp [level,h₀,h] at he ⊢
  all_goals rcases hs with hs|hs|hs <;> simp [hs] at h₂ ⊢ <;> omega

end VASS.Ordinary.Raw.Reward.Layers.Peel
