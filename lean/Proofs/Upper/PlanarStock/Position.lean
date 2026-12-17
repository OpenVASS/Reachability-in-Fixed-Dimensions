import Statements.PlanarStock
import Proofs.Upper.ProjectedStack.Before
import Proofs.Upper.Conic.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

@[simp] theorem active_iff : k ∈ active a l r ↔ l ≤ k.val ∧ k.val < r ∧ 0 < a k := by
  simp [active]

theorem pos_full (m : Fin n → Stock d) (a : Fin n → ℝ) (hs : n ≤ s) :
    pos m a s = ∑ k, rescale m a k := before_full _ hs

theorem pos_step (m : Fin n → Stock d) (a : Fin n → ℝ) (k : Fin n) :
    pos m a (k.val+1) = pos m a k.val + a k • m k := before_step _ _

theorem pos_add (m : Fin n → Stock d) (a b : Fin n → ℝ) (s : ℕ) :
    pos m (a+b) s = pos m a s + pos m b s := by
  unfold pos beforeSum
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl fun k _ => by by_cases h : k.val < s <;> simp [h,rescale,add_smul]

theorem pos_sub (m : Fin n → Stock d) (a b : Fin n → ℝ) (s : ℕ) :
    pos m (a-b) s = pos m a s - pos m b s := by
  unfold pos beforeSum
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun k _ => by by_cases h : k.val < s <;> simp [h,rescale,sub_smul]

theorem pos_smul (m : Fin n → Stock d) (x : ℝ) (a : Fin n → ℝ) (s : ℕ) :
    pos m (x • a) s = x • pos m a s := by
  unfold pos beforeSum
  rw [Finset.smul_sum]
  exact sum_congr rfl fun k _ => by by_cases h : k.val < s <;> simp [h,rescale,mul_smul]

def cut (a : Fin n → ℝ) (s : ℕ) : Fin n → ℝ := fun k => if k.val < s then a k else 0

theorem pos_cut (m : Fin n → Stock d) (a : Fin n → ℝ) (p s : ℕ) :
    pos m (cut a p) s = pos m a (min s p) := by
  unfold pos beforeSum
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k.val < s <;> by_cases h' : k.val < p <;> simp [h,h',rescale,cut]

theorem cost_eq (m : Fin n → Stock d) (ha : ∀ k, 0 ≤ a k) :
    (∑ k, variation (rescale m a k)) = ∑ k, rescale (variation ∘ m) a k :=
  sum_congr rfl fun k _ => variation_smul (ha k) (m k)

theorem cost_mono (m : Fin n → Stock d) (hb : ∀ k, 0 ≤ b k) (ha : ∀ k, b k ≤ a k) :
    (∑ k, variation (rescale m b k)) ≤ ∑ k, variation (rescale m a k) := by
  rw [cost_eq _ hb,cost_eq _ (fun k => (hb k).trans (ha k))]
  apply sum_le_sum
  intro k _ i
  exact mul_le_mul_of_nonneg_right (ha k) (abs_nonneg _)

end StockPath
end VASS.Ordinary.Raw.Terminal
