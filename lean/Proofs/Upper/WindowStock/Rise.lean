import Proofs.Upper.WindowStock.Factors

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

theorem charge (h : Pieces X G s U P A m C B L₀ φ Λ n)
    (hw : Window X G r U P A.precision Z M₀ T) (hr : r.inside s) (hu : u.inside r)
    (hq : m ≤ q) (hf : a₀ ≤ f)
    (he : q*L₀*w ≤ C^4 * (max (X.cost u) 0 + L₀*a₀ +
      q*L₀*X.bill G u (U \ P) A.precision)) :
    q*L₀*w ≤ C^4 * (T + L₀*f + q*L₀*Z) := by
  have hl := h.margin.lpos.le
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hw.cost _ hu) (mul_le_mul_of_nonneg_left hf hl))
      (mul_le_mul_of_nonneg_left (hw.bills h.runs hr hu)
        (mul_nonneg (h.margin.mpos.le.trans hq) hl))) (by positivity))

theorem forward (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (hw : Window X G r U P A.precision Z M₀ T) (hr : r.inside s) (hu : u.inside r) (hg : u.good)
    (hq : m ≤ q) (he : L₀ ≤ x) (hy : Rise X u P q x)
    (hc : Close X G u U P u.lo x) (hf : X.start u P ≤ f) :
    q*L₀*X.finish u P ≤ C^4 * (T + L₀*f + q*L₀*Z) := by
  have h' := hu.trans hr
  exact h.charge hw hr hu hq hf (h.margin.toLimits.forward hh (h.runs.sub h' hg)
    (h.nested.sub h' Subset.rfl) (h.root.trans (Layout.roots_inside h')) h.margin.mone
    hq h.margin.lone he hy hc)

theorem backward (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (hw : Window X G r U P A.precision Z M₀ T) (hr : r.inside s) (hu : u.inside r) (hg : u.good)
    (hq : m ≤ q) (he : L₀ ≤ x) (hy : Rise X u P q x)
    (hc : Close X G u U P u.last x) (hf : X.finish u P ≤ f) :
    q*L₀*X.start u P ≤ C^4 * (T + L₀*f + q*L₀*Z) := by
  have h' := hu.trans hr
  exact h.charge hw hr hu hq hf (h.margin.toLimits.backward hh (h.runs.sub h' hg)
    (h.nested.sub h' Subset.rfl) (h.root.trans (Layout.roots_inside h')) h.margin.mone
    hq h.margin.lone he hy hc)

theorem comparable (h : Pieces X G s U P A m C B L₀ φ Λ n) (hh : HighBelow d I J K O A m C U.card)
    (hw : Window X G r U P A.precision Z M₀ T) (hr : r.inside s)
    (hu : u.inside r) (hg : u.good) (he : L₀ ≤ x) (hy : Rise X u P (C^10) x)
    (hc : Close X G u U P u.lo x ∨ Close X G u U P u.last x) (hz : PositiveShift X G s U P) :
    X.height r P ≤ C^10*(Z+T/L₀) := by
  have hq := h.margin.room.trans (h.margin.up (by decide : 1 ≤ 10))
  have hx := h.runs.sub hr hw.good
  have hp := h.root.trans (Layout.roots_inside hr)
  have h₀ (w : ℝ) := h.margin.toLimits.compare_factor (w:=w) (hw.z_nonneg h.runs hr) hw.t_nonneg
    h.margin.lpos (hx.height_nonneg P) (h.compare_height hz hw hr)
  rcases hc with hc|hc
  · exact h₀ _ (h.compare_output hz hw hr (hu.times hg.last_mem)).2
      (h.forward hh hw hr hu hg hq he hy hc (hx.toFollows.input_le hp (hu.times hg.lo_mem)))
  exact h₀ _ (h.compare_input hz hw hr (hu.times hg.lo_mem))
    (h.backward hh hw hr hu hg hq he hy hc (X.output_le (hu.times hg.last_mem) _))

end Pieces

end VASS.Ordinary.Travel.Pricing
