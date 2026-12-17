import Statements.PriceFilter
import Proofs.Upper.TimedPrices.Theorem
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}

noncomputable def prune (δ : ℝ) (m : Fin (n+1) → I → ℝ) (k : Fin (n+1)) (i : I) :=
  if δ ≤ m k i then m k i else 0

noncomputable def highPart (r : ℝ) := if 1 ≤ r then r else 0

theorem highPart_mono : Monotone highPart := by
  intro x y h
  unfold highPart
  split
  · rename_i hx
    rw [if_pos (hx.trans h)]
    exact h
  split <;> linarith

theorem highPart_bounds (hr : 0 ≤ r) : r - 1 ≤ highPart r ∧ highPart r ≤ r := by
  unfold highPart
  split <;> constructor <;> linarith

theorem prune_nonneg (hδ : 0 < δ) (m : Fin (n+1) → I → ℝ) : 0 ≤ prune δ m := by
  intro k i
  change 0 ≤ if δ ≤ m k i then m k i else 0
  split
  · exact hδ.le.trans ‹_›
  exact le_rfl

theorem prune_bounds (hm : 0 ≤ m) (hδ : 0 < δ) (t : ℕ) (i : I) :
    0 ≤ price m t i - price (prune δ m) t i ∧
      price m t i - price (prune δ m) t i ≤ ((n:ℝ)+1)*δ := by
  unfold price
  rw [← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro k _
    unfold prune
    have h : 0 ≤ m k i := hm k i
    split
    · split <;> linarith
    exact sub_nonneg.mpr le_rfl
  calc
    _ ≤ ∑ _ : Fin (n+1), δ := by
      apply Finset.sum_le_sum
      intro k _
      unfold prune
      split
      · split <;> linarith
      linarith
    _ = _ := by simp

noncomputable def adjusted (m : Fin (n+1) → I → ℝ) (a : J → ℝ) (B δ : ℝ)
    (hb : 0 ≤ B) (hδ : 0 < δ) : Quote I J where
  rate t i := highPart (B * price (prune δ m) t i)
  fee j := max 1 (B * a j)
  decreasing := fun _ _ h i => highPart_mono (mul_le_mul_of_nonneg_left
    (price_antitone (prune_nonneg hδ m) h i) hb)
  high t i := by unfold highPart; split <;> simp_all
  fee_high _ := le_max_left _ _

theorem rate_change (hm : 0 ≤ m) (hb : 0 ≤ B) (hδ : 0 < δ)
    (he : B*((n:ℝ)+1)*δ ≤ 1) (t : ℕ) (i : I) :
    |B * price m t i - (adjusted m a B δ hb hδ).rate t i| ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := prune_bounds hm hδ t i
  have h₃ := mul_le_mul_of_nonneg_left h₂ hb
  have h₄ := mul_nonneg hb h₁
  obtain ⟨h₅,h₆⟩ := highPart_bounds (mul_nonneg hb
    (show 0 ≤ price (prune δ m) t i from price_nonneg (prune_nonneg hδ m) t i))
  dsimp only [adjusted]
  rw [abs_le]
  constructor <;> linarith

theorem fee_change (ha : 0 ≤ a) (hb : 0 ≤ B) (hδ : 0 < δ) (j : J) :
    |B * a j - (adjusted m a B δ hb hδ).fee j| ≤ 2 := by
  have := mul_nonneg hb (show 0 ≤ a j from ha j)
  dsimp only [adjusted]
  rw [abs_le]
  rcases le_total 1 (B*a j) with h|h
  · rw [max_eq_right h]
    constructor <;> linarith
  rw [max_eq_left h]
  constructor <;> linarith

end VASS.Linear.Timeline
