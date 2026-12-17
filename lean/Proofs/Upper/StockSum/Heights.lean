import Proofs.Upper.StockSum.Absorb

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

namespace Pieces

theorem money (h : Pieces X G s U P A m C B L₀ φ Λ n) :
    let f := X.bill G s U A.precision + max (X.cost s) 0
    Λ.costs X G U P A.precision B 0 n ≤
      2*B*(C*Λ.heights X P 0 n + 3*f)+f := by
  have hw := h.window (h.greedy.pos h.runs.good) le_rfl
  have hi := (h.greedy.band le_rfl 0)
  have hm := hw.height_nonneg h.runs hi
  have hz := h.sum_bills
  have hh := (h.margin.card h.runs (h.root.trans (G.roots_sub s U))).trans h.margin.room
  rw [h.total_budget]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hh hm)
    (hz.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _))
      (by norm_num)))) (mul_nonneg (by norm_num) h.margin.bpos.le))
    ((le_max_left _ _).trans (le_add_of_nonneg_left (h.runs.bill_nonneg _)))

theorem heights (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (ha : X.above s P (-1)) :
    Λ.heights X P 0 n ≤ C^32*(X.bill G s U A.precision + max (X.cost s) 0) := by
  have hw := h.window (h.greedy.pos h.runs.good) le_rfl
  have hi := h.greedy.band le_rfl 0
  have h₀ := le_max_right (X.cost s) 0
  have hf := add_nonneg (h.runs.bill_nonneg A.precision) h₀
  obtain ⟨p,hp,hn⟩ := h.margin.toLimits.length
  have he := h.sum_windows_bound hh ha hp (rfl : p+p+2 = p+p+2)
  refine h.margin.absorb hf (hw.height_nonneg h.runs hi) (hw.z_nonneg h.runs hi)
    (h.sum_bills.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₀) (by norm_num)))
    hw.t_nonneg h.money hn (he.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₀)
    (Nat.cast_nonneg _)) le_rfl

theorem sum_basic (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (ha : X.above s P (-1)) :
    (∑ j ∈ range n, X.basic G (Λ.piece j) U P A.precision) ≤
      C^34*(X.bill G s U A.precision + max (X.cost s) 0) := by
  let f := X.bill G s U A.precision + max (X.cost s) 0
  have h₀ := le_max_right (X.cost s) 0
  have hf : 0 ≤ f := add_nonneg (h.runs.bill_nonneg _) h₀
  have hc := h.margin.pos
  have hw := h.window (h.greedy.pos h.runs.good) le_rfl
  have hm := hw.height_nonneg h.runs (h.greedy.band le_rfl 0)
  have hh' := (h.margin.card h.runs (h.root.trans (G.roots_sub s U))).trans h.margin.room
  have h₁ := mul_le_mul hh' (h.heights hh ha) hm hc.le
  have h₂ := h.sum_bills.trans (mul_le_mul_of_nonneg_left
    (show X.bill G s U A.precision ≤ f from le_add_of_nonneg_right h₀) (by norm_num))
  simp only [Track.basic,sum_add_distrib,← mul_sum]
  rw [← Nat.Ico_zero_eq_range]
  change (P.card:ℝ)*Λ.heights X P 0 n + Λ.bills X G (U \ P) A.precision 0 n ≤ C^34*f
  change (P.card:ℝ)*Λ.heights X P 0 n ≤ C*(C^32*f) at h₁
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h.margin.base hf,
    mul_le_mul_of_nonneg_right
      (h.margin.add_pow (by decide : 33 < 34) (by decide : 1 < 34)) hf,hf]

end Pieces

end VASS.Ordinary.Travel.Pricing
