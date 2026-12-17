import Statements.Ranks
import Mathlib.Tactic.SplitIfs

/-! The two selection rules, all critical sums and the exceptional
level-two records. These are arithmetic implications. They do not assume
that a failed store lowers rank without a nonzero restricted row. -/

namespace VASS.Rank

@[simp] theorem charge_reserved (q : ℕ) : charge q true = q := by simp [charge]

theorem rank_charge (q : ℕ) (r : Bool) : q ≤ charge q r ∧ charge q r ≤ q+1 := by
  unfold charge
  split <;> omega

theorem rank_one (r : Rule) (p f : ℕ) :
    selection r p f = 1 ↔ p = 0 ∨ f ≤ r.shift := by
  unfold selection
  split <;> omega

theorem high {r : Rule} {p f j : ℕ} (hj : 3 ≤ j) :
    j ≤ selection r p f ↔ j ≤ p ∧ r.shift < f ∧ 2*j+r.shift ≤ p+f := by
  unfold selection
  split <;> omega

theorem critical : Critical := by
  intro r j p f p' f' hj h hp hf e
  have hl := (high hj).mp e
  have hu := mt (high (r := r) (p := p) (f := f) (j := j+1) (by omega)).mpr
    (show ¬j+1 ≤ selection r p f by omega)
  omega

theorem two_losses : TwoLosses := by
  intro r j p f p' f' hj h hp hf he
  refine Nat.lt_of_not_ge fun g => ?_
  have := critical r j p f p' f' hj h hp hf g
  omega

theorem exceptional : Exceptional := by
  intro r p q reserved hp h
  cases r <;> cases reserved <;> simp [selection,Rule.shift,charge] at h ⊢
  all_goals split_ifs at h <;> omega

theorem low {j : ℕ} (hj : 2 ≤ j) (r : Rule) (p f : ℕ)
    (h : p+f ≤ 2*j+1+r.shift ∨ p ≤ j) : selection r p f ≤ j := by
  unfold selection
  split <;> omega

theorem top_levels : TopLevels := by
  intro i p f hi
  refine ⟨fun e => low (by omega) _ _ _ (.inl ?_),
    fun e => low (by omega) _ _ _ (.inl ?_),?_⟩
  · simp only [Rule.shift];omega
  · simp only [Rule.shift];omega
  · unfold slot;omega

theorem top_known {i p q p' f' : ℕ} (hi : 4 ≤ i) (h : p+q ≤ 2*i-1)
    (g : p'+f' < p + charge q true) : selection .positive p' f' ≤ i-2 := by
  rw [charge_reserved] at g
  exact (top_levels i p' f' hi).1 (by omega)

theorem top_unknown {i p q p' f' : ℕ} (hi : 4 ≤ i) (h : p+q ≤ 2*i-2)
    (g : p'+f' < p + charge q true) : selection .ordinary p' f' ≤ i-2 := by
  rw [charge_reserved] at g
  exact (top_levels i p' f' hi).2.1 (by omega)

theorem new_group {j p q p' f' : ℕ} (hj : 3 ≤ j) (h : p+q ≤ 2*j)
    (g : p'+f' < p+q ∨ p' < j) : selection .ordinary p' f' < j :=
  Nat.lt_of_le_of_lt (low (j := j-1) (by omega) _ _ _ (by simp only [Rule.shift];omega)) (by omega)

theorem slot_drop {j u v : ℕ} (hj : 2 ≤ j) (h : slot u ≤ j) (e : v < u)
    (g : j ≤ slot v) : u = 2*j+1 ∧ v = 2*j := by
  unfold slot at *
  omega

/-- The obstruction to one more general rank at the top of an odd
route. After a single lost unit the positive rule can still be too high. -/
theorem odd_boundary {i : ℕ} (hi : 4 ≤ i) :
    selection .positive i (charge (i-1) true) = i-1 := by
  rw [charge_reserved]
  simp only [selection,Rule.shift]
  split <;> omega

end VASS.Rank
