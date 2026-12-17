import Statements.PieceBudget

/-! WA C.8, (C.17)–(C.18). Window sums bound the bill without
the root, the actual maximum stock on the root and the positive
cost of any subinterval. -/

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

def Span.clip (s r : Span) : Span := ⟨max s.lo r.lo,min s.hi r.hi⟩

noncomputable def Cuts.heights (Λ : Cuts) (X : Track d I J K O) (P : Finset O)
    (l j : ℕ) := ∑ a ∈ Ico l j, X.height (Λ.piece a) P

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

noncomputable def Cuts.bills (Λ : Cuts) (X : Track d I J K O) (G : Layout O)
    (V : Finset O) (E l j : ℕ) := ∑ a ∈ Ico l j, X.bill G (Λ.piece a) V E

noncomputable def Cuts.costs (Λ : Cuts) (X : Track d I J K O) (G : Layout O)
    (U P : Finset O) (E : ℕ) (B : ℝ) (l j : ℕ) :=
  ∑ a ∈ Ico l j, X.costBound G (Λ.piece a) U P E B

structure Window (X : Track d I J K O) (G : Layout O) (r : Span)
    (U P : Finset O) (E : ℕ) (Z M₀ T : ℝ) : Prop where
  good : r.good
  bill : X.bill G r (U \ P) E ≤ Z
  height : X.height r P ≤ M₀
  cost : ∀ u : Span, u.inside r → max (X.cost u) 0 ≤ T

def WindowCost : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (m C B L₀ : ℝ) (φ : ℕ → ℝ) (Λ : Cuts) (n : ℕ), Pieces X G s U P A m C B L₀ φ Λ n →
    (∀ l j, l < j → j ≤ n →
      Window X G (Λ.band l j) U P A.precision
        (Λ.bills X G (U \ P) A.precision l j) (Λ.heights X P l j)
        (Λ.costs X G U P A.precision B l j)) ∧
    Λ.costs X G U P A.precision B 0 n =
      2*B*((P.card:ℝ)*Λ.heights X P 0 n + Λ.bills X G (U \ P) A.precision 0 n) + X.cost s

end VASS.Ordinary.Travel.Pricing
