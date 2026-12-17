import Statements.PriceRise
import Proofs.Upper.PriceThreshold.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}

namespace Limits

theorem mpos (h : Limits A m C) : 0 < m := expensive_pos h.expense
theorem mone (h : Limits A m C) : 1 ≤ m := le_trans (by norm_num) h.large
theorem base (h : Limits A m C) : 100 ≤ C := h.large.trans h.room
theorem one (h : Limits A m C) : 1 ≤ C := h.mone.trans h.room
theorem pos (h : Limits A m C) : 0 < C := h.mpos.trans_le h.room

theorem pow (h : Limits A m C) {a j : ℕ} (hle : a ≤ j) : C^a ≤ C^j :=
  pow_le_pow_right₀ h.one hle

theorem up (h : Limits A m C) {a : ℕ} (hle : 1 ≤ a) : C ≤ C^a := by simpa using h.pow hle

theorem spare (h : Limits A m C) : C+1 ≤ C^2 := by nlinarith only [h.base]

theorem width_le (h : Limits A m C) : (A.width:ℝ) ≤ m := by
  linarith only [h.width,Nat.cast_nonneg (α:=ℝ) A.width]

end Limits

theorem Rounds.limits {e f : ℕ} (h : Rounds d e f m (n+1) A) (hc : m ≤ C) :
    Limits A m C := ⟨h.large,h.width,h.expense,h.compare,hc⟩

theorem decrease_factor (ha : a₀*w ≤ g+a₀*x) (hb : 0 ≤ a₁)
    (hle : a₁ ≤ a₀) (hg : 0 ≤ g) : a₁*w ≤ g+a₁*x := by
  rcases le_total w x with hc|hc
  · exact (mul_le_mul_of_nonneg_left hc hb).trans (le_add_of_nonneg_left hg)
  linarith only [ha,mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hc)]

theorem stock_mono (hv : V ⊆ U) (he : 0 ≤ v₀) : stock V v₀ ≤ stock U v₀ :=
  sum_le_sum_of_subset_of_nonneg hv (fun i _ _ => he i)

theorem le_stock (hi : i ∈ U) (he : 0 ≤ v₀) : v₀ i ≤ stock U v₀ :=
  single_le_sum (fun j _ => he j) hi

theorem stock_add [DecidableEq O] (hv : V ⊆ U) (v₀ : O → ℝ) :
    stock (U \ V) v₀ + stock V v₀ = stock U v₀ := sum_sdiff hv

variable [Fintype I] [Fintype O]

theorem Limits.card (h : Limits A m C) (hx : Runs X G s U A b) (hv : V ⊆ U) : (V.card:ℝ) ≤ m :=
  le_trans (Nat.cast_le.mpr ((card_le_card hv).trans hx.card.le)) h.width_le

theorem Runs.start_nonneg (hx : Runs X G s U A b) (P : Finset O) : 0 ≤ X.start s P :=
  stock_nonneg (hx.valid _ hx.good.lo_mem).left _

theorem Runs.finish_nonneg (hx : Runs X G s U A b) (P : Finset O) : 0 ≤ X.finish s P :=
  stock_nonneg (hx.valid _ hx.good.last_mem).right _

theorem Limits.collect (h : Limits A m C) (hx : Runs X G s U A b) (hu : W ⊆ U) (hg : 0 ≤ g)
    (hy : ∀ i ∈ W, x * (X s.last).output i ≤ C^3 * g) :
    x * X.finish s W ≤ C^4*g := by
  have h₁ := sum_le_sum hy
  rw [← mul_sum,sum_const,nsmul_eq_mul] at h₁
  have hc := h.pos
  exact h₁.trans ((mul_le_mul_of_nonneg_right ((h.card hx hu).trans h.room)
    (by positivity)).trans_eq (by ring))

end VASS.Ordinary.Travel.Pricing
