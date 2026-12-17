import Proofs.Upper.WindowStock.Rise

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

theorem Pieces.stock_bound (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (ha : X.above s P (-1)) (hp : C^20 ≤ (p:ℝ)) (hj : j = l+p+p+2) (hn : j < n)
    (hw : Window X G (Λ.band l (j+1)) U P A.precision Z M₀ T) :
    X.height (Λ.piece j) P ≤ M₀/C^28 + C^10*(Z+T/L₀) := by
  have hr := h.greedy.band hn l
  have hc := h.margin.pos
  by_cases hz : PositiveShift X G s U P
  · obtain ⟨u,hu,hg,x,he,hy,hq⟩ := h.either hp hj hn
    have hm := h.comparable hh hw hr hu hg he hy hq hz
    have hv := (h.runs.sub hr hw.good).toFollows.height_sub
      (h.root.trans (Layout.roots_inside hr)) (Λ.piece_sub (by omega : l ≤ j)
      (Nat.lt_succ_self j)) (Λ.valid j)
    exact (hv.trans hm).trans (le_add_of_nonneg_left
      (div_nonneg (hw.height_nonneg h.runs hr) (by positivity)))
  obtain ⟨u,hu,hg,x,he,hy,hq,hf⟩ := h.single hp hj hn ha hz
  have hs := h.forward hh hw hr hu hg (h.margin.room.trans (h.margin.up (by decide)))
    he hy hq (hw.input h.runs.toFollows h.root hr (hu.times hg.lo_mem))
  rw [← hf]
  exact h.margin.toLimits.last_factor (hw.z_nonneg h.runs hr) hw.t_nonneg h.margin.lpos hs

theorem Pieces.window_stock (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (ha : X.above s P (-1)) (hp : C^20 ≤ (p:ℝ)) (hj : j = l+p+p+2) (hn : j < n) :
    X.height (Λ.piece j) P ≤ Λ.heights X P l (j+1)/C^28 +
      C^10 * (Λ.bills X G (U \ P) A.precision l (j+1) +
        Λ.costs X G U P A.precision B l (j+1)/L₀) :=
  h.stock_bound hh ha hp hj hn (h.window (by omega) hn)

theorem window_stock : WindowStock := by
  intro d I J K O _ _ _ _ X G s U P A m C B L₀ φ Λ n l j p h hh ha hp hj hn
  exact h.window_stock hh ha hp hj hn

end VASS.Ordinary.Travel.Pricing
