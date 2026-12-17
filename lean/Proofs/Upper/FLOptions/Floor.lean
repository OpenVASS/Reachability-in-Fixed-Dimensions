import Statements.Residual
import Proofs.Upper.FLOptions.Charge

/-! Select the finite enlargement before the prices are known.
The power cutoff and the number of positions only affect this family. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Travel.Pricing Linear Linear.Ordered Linear.Ledger Linear.Grouping Retain Matrix
open scoped Classical

variable {d D n P r : ℕ} {S : Positions d n P} {t : Fin n} {G w : List (Arc d)}
    {y : List (Arc (d+1))} {T R : Finset (Fin d)}

theorem finite_options {K : Type} [Fintype K] (S : Positions d n P)
    (time : K → Fin n) (word : K → List (Arc d)) (B : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (date : U → Fin n) (new : U → List (Arc d)),
      (∀ j, S.accepts (date j) (new j)) ∧
      ∀ k u, S.accepts (time k) u → u.length ≤ B * (word k).length →
        ∃ j, date j = time k ∧ new j = u := by
  classical
  let pool (k : K) :=
    (words S.graph (B * (word k).length)).toFinset.filter (S.accepts (time k))
  let U := Σ k : K, ↥(pool k)
  refine ⟨U, inferInstance, fun j => time j.1, fun j => j.2.val,
    fun j => (Finset.mem_filter.mp j.2.property).2, ?_⟩
  intro k u hu hl
  have hm : u ∈ pool k := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (words_mem _ _ _ hu.1.trace.subset hl), hu⟩
  exact ⟨⟨k, u, hm⟩, rfl, rfl⟩

noncomputable def offset (S : Positions d n P) (a : Fee d P → ℝ) (w : List (Arc d)) :=
  a ⬝ᵥ spent S.letter [liftRow (effect w)]

theorem offset_le {a : Fee d P → ℝ} (ha : 0 ≤ a) {u : List (Arc d)}
    (hb : ∀ j, spent S.letter [liftRow (effect u)] j ≤
      r * spent S.letter [liftRow (effect w)] j) :
    offset S a u ≤ r * offset S a w := by
  unfold offset dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb j) (ha j)

theorem movement_bound (hg : BoundUpdates S.graph D) (ha : S.accepts t w) (i : Fin d) :
    |liftRow (effect w) i| ≤ (D : ℝ) * w.length := by
  have hb := effect_bound ha.1.trace.subset i D (fun e he => hg e he i)
  simpa [liftRow, mul_comm] using Retain.abs_cast hb

theorem charged_floor {B : ℕ} (hv : S.Valid) (hG : G ⊆ S.graph)
    (hw : (short S G).accepts t w) {a : Fee d P → ℝ} (ha : 0 ≤ a) (p q : Stock d)
    (hok : ∀ u : List (Arc d), S.accepts t u → u.length ≤ B * w.length →
      0 ≤ (∑ i ∈ T, p i * liftRow (effect u) i) + offset S a u)
    (hnear : ∀ u : List (Arc d), S.accepts t u →
      (∑ i ∈ T, p i * liftRow (effect u) i) - 1/2 * u.length ≤ q ⬝ᵥ liftRow (effect u)) :
    TestFloor (charged S G t w) axis q (offset S a w) (1/2) B := by
  intro r _ hr y hy
  obtain ⟨ho, hl, hs⟩ := charged_substitute hv hG hw hy
  have h₁ := hok _ ho (hl.trans (Nat.mul_le_mul_right _ hr))
  have h₂ := offset_le (S := S) (w := w) ha hs
  have h₃ := hnear _ ho
  have h₄ : ((Inventory.erase y).length : ℝ) ≤ y.length :=
    Nat.cast_le.mpr (Inventory.erase_length y)
  unfold reserve value
  rw [axis_read]
  linarith only [h₁, h₂, h₃, h₄]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
