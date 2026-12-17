import Statements.TrackTransform

/-! Removing selected root sites. The first estimate is used
for a good site in WA C.7. The one-sided estimate at the
left endpoint is needed in C.5. Constant observations in C.10
pay for net change, even if their stocks are never matched. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {R₀ : ℕ → Finset O} {T : ℝ}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

structure Removal (X Y : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O)
    (A : Data) (t : ℕ) (b δ ρ : ℝ) : Prop where
  runs : Runs Y G s (U \ P) A (b + A.expense * (δ+ρ))
  load : ∀ E, Y.load s E ≤ X.load s E
  calm : ∀ H : Layout O, H.Refines G s (U \ P) →
    ∀ T, H.calm s (U \ P) Y.rate T ↔ H.calm s (U \ P) X.rate T
  cost : |X.cost s - Y.cost s| ≤ 2*(δ+ρ)*X.bill G s U A.precision
  first : t = s.lo → Y.cost s - X.cost s ≤
    2*ρ*G.sum s P + (δ+ρ)*X.load s A.precision
  fixed : G.fixed s P (fun a => (X a).price) → |X.cost s - Y.cost s| ≤ ρ * X.net G s P
  keeps : ∀ a, ∀ i ∉ P, (Y a).input i = (X a).input i ∧ (Y a).output i = (X a).output i
  bill : ∀ E, Y.bill G s (U \ P) E + X.net G s P = X.charge G s U (U \ P) E

def RootRemoval : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b δ ρ : ℝ) (t : ℕ), Runs X G s U A b → P ⊆ G.roots s U →
    0 ≤ δ → 0 ≤ ρ → t ∈ s.times → G.calm s P X.rate δ → Close X G s U P t ρ →
    ∃ Y, Removal X Y G s U P A t b δ ρ

end VASS.Ordinary.Travel.Pricing
