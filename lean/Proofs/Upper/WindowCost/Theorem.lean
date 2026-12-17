import Proofs.Upper.WindowCost.Bounds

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

namespace Window

theorem bills (hw : Window X G r U P A.precision Z M₀ T) (hx : Runs X G s U A b) (hr : r.inside s)
    (hu : u.inside r) : X.bill G u (U \ P) A.precision ≤ Z :=
  ((hx.sub hr hw.good).partial_bill hu sdiff_subset _).trans hw.bill

theorem z_nonneg (hw : Window X G r U P A.precision Z M₀ T) (hx : Runs X G s U A b) (hr : r.inside s) :
    0 ≤ Z := ((hx.sub hr hw.good).without_nonneg _ _).trans hw.bill

theorem height_nonneg (hw : Window X G r U P A.precision Z M₀ T) (hx : Runs X G s U A b) (hr : r.inside s) :
    0 ≤ M₀ := ((hx.sub hr hw.good).height_nonneg _).trans hw.height

theorem t_nonneg (hw : Window X G r U P A.precision Z M₀ T) : 0 ≤ T :=
  (le_max_right _ _).trans (hw.cost r (inside.refl r))

theorem input (hw : Window X G r U P A.precision Z M₀ T) (hx : Follows X G s U) (hp : P ⊆ G.roots s U)
    (hr : r.inside s) (ht : t ∈ r.times) : stock P (X t).input ≤ M₀ :=
  ((hx.sub hr).input_le (hp.trans (Layout.roots_inside hr)) ht).trans hw.height

theorem output (hw : Window X G r U P A.precision Z M₀ T) (ht : t ∈ r.times) :
    stock P (X t).output ≤ M₀ := (X.output_le ht P).trans hw.height

end Window

theorem window_cost : WindowCost := by
  intro d I J K O _ _ _ _ X G s U P A m C B L₀ φ Λ n h
  exact ⟨fun _ _ hl hj => h.window hl hj,h.total_budget⟩

end VASS.Ordinary.Travel.Pricing
