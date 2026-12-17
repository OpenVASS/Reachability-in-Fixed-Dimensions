import Statements.WindowStock
import Proofs.Upper.WindowRise.Theorem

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

theorem compare_stock (h : Pieces X G s U P A m C B L₀ φ Λ n) (hz : PositiveShift X G s U P)
    (hw : Window X G r U P A.precision Z M₀ T) (hr : r.inside s)
    (hu : u.inside r) (hg : u.good) :
    X.finish u P ≤ C*(X.start u P + Z) ∧ X.start u P ≤ C*(X.finish u P + Z) := by
  have hx := h.runs.sub (hu.trans hr) hg
  have ha := h.margin.compare.trans h.margin.room
  have hb := hw.bills h.runs hr hu
  obtain ⟨h₁,h₂⟩ := (root_stock X G s U P A 1 h.runs h.nested h.root).2 hz u (hu.trans hr) hg
  exact ⟨h₁.trans (mul_le_mul ha (add_le_add le_rfl hb)
    (add_nonneg (hx.start_nonneg _) (hx.without_nonneg _ _)) h.margin.pos.le),
    h₂.trans (mul_le_mul ha (add_le_add le_rfl hb)
      (add_nonneg (hx.finish_nonneg _) (hx.without_nonneg _ _)) h.margin.pos.le)⟩

theorem compare_output (h : Pieces X G s U P A m C B L₀ φ Λ n) (hz : PositiveShift X G s U P)
    (hw : Window X G r U P A.precision Z M₀ T) (hr : r.inside s)
    (ht : t ∈ r.times) :
    stock P (X t).output ≤ C*(X.start r P + Z) ∧
    X.start r P ≤ C*(stock P (X t).output + Z) :=
  h.compare_stock hz hw hr (closed_inside hw.good.lo_mem ht)
    (Nat.lt_succ_of_le (mem_times.mp ht).1)

theorem compare_input (h : Pieces X G s U P A m C B L₀ φ Λ n) (hz : PositiveShift X G s U P)
    (hw : Window X G r U P A.precision Z M₀ T) (hr : r.inside s)
    (ht : t ∈ r.times) :
    X.start r P ≤ C*(stock P (X t).input + Z) := by
  rcases (mem_times.mp ht).1.eq_or_lt with he|he
  · subst t
    exact le_trans (le_add_of_nonneg_right (hw.z_nonneg h.runs hr)) (le_mul_of_one_le_left
      (add_nonneg ((h.runs.sub hr hw.good).start_nonneg _) (hw.z_nonneg h.runs hr))
      h.margin.one)
  have ht' := mem_times.mp ht
  have hv : t-1 ∈ r.links := mem_links.mpr (by omega)
  have h₁ := (h.compare_output hz hw hr (link_left hv)).2
  rwa [h.runs.toFollows.stock_match h.root (hr.links hv),Nat.sub_add_cancel (by omega : 1 ≤ t)]
    at h₁

theorem compare_height (h : Pieces X G s U P A m C B L₀ φ Λ n) (hz : PositiveShift X G s U P)
    (hw : Window X G r U P A.precision Z M₀ T) (hr : r.inside s) :
    X.height r P ≤ C*(X.start r P + Z) := by
  have hx := h.runs.sub hr hw.good
  have hf := hw.z_nonneg h.runs hr
  exact Track.height_le hw.good
    ((le_add_of_nonneg_right hf).trans (le_mul_of_one_le_left
      (add_nonneg (hx.start_nonneg P) hf) h.margin.one))
    (fun _ ht => (h.compare_output hz hw hr ht).1)

end Pieces

end VASS.Ordinary.Travel.Pricing
