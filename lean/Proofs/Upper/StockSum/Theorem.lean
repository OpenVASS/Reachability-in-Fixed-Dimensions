import Proofs.Upper.StockSum.Heights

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
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Margin.pay (h : Margin A m C B L₀) (hf : 0 ≤ f)
    (h₁ : w ≤ C^34*(f+max g 0)) (h₂ : 0 ≤ L₀^3*(B*w+g)) :
    -g ≤ L₀^5*f ∧ L₀^3*(B*w+g) ≤ L₀^5*(f+max g 0) := by
  have hl := h.lpos
  have hv := add_nonneg hf (le_max_right g 0)
  have he : B*C^34 ≤ L₀ := by
    rw [h.cutoff,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.pow (by decide)) h.bpos.le
  have hw : B*w ≤ L₀*(f+max g 0) :=
    (mul_le_mul_of_nonneg_left h₁ h.bpos.le).trans ((mul_assoc ..).ge.trans
      (mul_le_mul_of_nonneg_right he hv))
  have hp : L₀+1 ≤ L₀^2 := by nlinarith only [h.base.trans h.c_le]
  constructor
  · rcases le_total g 0 with hg|hg
    · rw [max_eq_right hg,add_zero] at hw
      have h₃ := nonneg_of_mul_nonneg_right h₂ (by positivity)
      linarith only [hw,h₃,mul_le_mul_of_nonneg_right (h.lpow (by decide : 1 ≤ 5)) hf]
    exact (neg_nonpos.mpr hg).trans (by positivity)
  rw [show L₀^5 = L₀^3*L₀^2 by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hw,hf,le_max_left g 0,mul_le_mul_of_nonneg_right hp hv]

theorem Pieces.control (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (ha : X.above s P (-1)) :
    Control X G s U A.precision (L₀^6) := by
  obtain ⟨H,hd,he⟩ := h.combine
  obtain ⟨h₁,h₂⟩ := h.margin.pay (h.runs.bill_nonneg _) (h.sum_basic hh ha)
    (hd.regular.sum_nonneg.trans he)
  have hl := h.margin.lpos
  have h₃ : L₀^5+1 ≤ L₀^6 := by
    linarith only [mul_le_mul_of_nonneg_right (h.margin.base.trans h.margin.c_le)
      (by positivity : 0 ≤ L₀^5),one_le_pow₀ (n:=5) h.margin.lone]
  exact Control.of_bounds h.runs (by positivity) h₃ h₁ ⟨H,hd,he.trans h₂⟩

theorem stock_sum : StockSum := by
  intro d I J K O _ _ _ _ X G s U P A m C B L₀ φ Λ n h hh ha
  exact ⟨h.heights hh ha,h.control hh ha⟩

variable [Fintype J]

theorem Margin.bounded (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hs : Loss.steps A.width ≤ n) (hi : Through d I J K O A C (U.card-1))
    (hh : HighBelow d I J K O A m C U.card)
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hd : LowerDepth d I J K O A C U.card k₀ (U \ P).card)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (hne : P.Nonempty) (hk : X.Rank G s U k₀) (ha : X.above s P (-1)) :
    Control X G s U A.precision (L₀^6) := by
  obtain ⟨φ,hφ⟩ := price_gauge X G s U P L₀ h.lpos
  obtain ⟨Λ,N,h'⟩ := h.pieces hrd hs hi hl hd hx hn hp hne hk hφ
  exact h'.control hh ha

theorem bounded_start : BoundedStart := by
  intro d I J K O _ _ _ _ _ X G s U P A m C B L₀ k₀ n h hrd hs hi hh hl hd hx hn hp hne hk ha
  exact h.bounded hrd hs hi hh hl hd hx hn hp hne hk ha

end VASS.Ordinary.Travel.Pricing
