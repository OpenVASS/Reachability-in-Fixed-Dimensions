import Proofs.Upper.StockSum.Overlap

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

omit [DecidableEq O] in
theorem Runs.height_bill (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U) (E : ℕ) :
    X.height s P ≤ X.bill G s U E :=
  (hx.toFollows.height_bound hx.good hp).trans
    ((hx.regular.sum_le (inside.refl _) (hp.trans (G.roots_sub s U))).trans
      (le_add_of_nonneg_left (hx.load_nonneg E)))

namespace Pieces

theorem sum_bills (h : Pieces X G s U P A m C B L₀ φ Λ n) :
    Λ.bills X G (U \ P) A.precision 0 n ≤ 3*X.bill G s U A.precision := by
  have h₁ := h.greedy.bill h.runs A.precision
  have h₂ := h.runs.bill_sub (inside.refl s) (sdiff_subset (t:=P)) A.precision
  unfold Cuts.bills
  simpa using h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 3))

theorem first_max (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j < n) :
    X.height (Λ.piece j) P ≤ X.bill G s U A.precision :=
  (h.runs.toFollows.height_sub h.root (h.greedy.piece hj) (Λ.valid j)).trans
    (h.runs.height_bill h.root _)

theorem sum_windows_bound (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (ha : X.above s P (-1))
    (hp : C^20 ≤ (p:ℝ)) (he : N = p+p+2) :
    Λ.heights X P 0 n ≤ (N:ℝ)*X.bill G s U A.precision +
      ((N:ℝ)+1)*(Λ.heights X P 0 n/C^28 +
        C^10*(Λ.bills X G (U \ P) A.precision 0 n +
          Λ.costs X G U P A.precision B 0 n/L₀)) := by
  let χ := fun i => X.height (Λ.piece i) P/C^28 +
    C^10*(X.bill G (Λ.piece i) (U \ P) A.precision +
      X.costBound G (Λ.piece i) U P A.precision B/L₀)
  have hv (l j : ℕ) : (∑ i ∈ Ico l j, χ i) = Λ.heights X P l j/C^28 +
      C^10*(Λ.bills X G (U \ P) A.precision l j + Λ.costs X G U P A.precision B l j/L₀) := by
    simp only [χ,Cuts.heights,Cuts.bills,Cuts.costs,sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul]
  have hn (j) (hj : j < n) : 0 ≤ χ j :=
    add_nonneg (div_nonneg ((h.run hj).height_nonneg _) (pow_nonneg h.margin.pos.le _))
      (mul_nonneg (pow_nonneg h.margin.pos.le _) (add_nonneg ((h.run hj).without_nonneg _ _)
        (div_nonneg (h.nonneg hj) h.margin.lpos.le)))
  rw [← hv,show Λ.heights X P 0 n = ∑ i ∈ range n, X.height (Λ.piece i) P by
    simp [Cuts.heights],Nat.Ico_zero_eq_range]
  apply sum_windows (h.runs.bill_nonneg _) hn (fun _ hj => h.first_max hj)
  intro j hj hj'
  rw [hv]
  exact h.window_stock hh ha hp (by omega) hj

end Pieces

end VASS.Ordinary.Travel.Pricing
