import Statements.GreedyPieces

/-! WA C.7–C.8. Every restriction of a greedy piece has a
signed budget using the actual maximum on that restriction.
The cost on any subinterval can be bounded by paying for
the two discarded ends. -/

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

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

def LowerDepth (d : ℕ) (I J K O : Type) [Fintype I] [Fintype K] [Fintype O]
    [DecidableEq O] (A : Data) (C : ℝ) (N k₀ l : ℕ) :=
  ∀ {X : Track d I J K O} {G : Layout O} {s : Span} {U P : Finset O},
    U.card = N → Runs X G s U A 1 → G.Nested s U → P ⊆ G.roots s U → P.Nonempty →
    X.Rank G s U k₀ → (U \ P).card < l → Control X G s U A.precision C

noncomputable def Track.basic (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (E : ℕ) : ℝ :=
  P.card * X.height s P + X.bill G s (U \ P) E

noncomputable def Track.costBound (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (E : ℕ) (B : ℝ) : ℝ :=
  2*B*X.basic G s U P E + X.cost s

structure Pieces (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (A : Data) (m C B L₀ : ℝ) (φ : ℕ → ℝ) (Λ : Cuts) (n : ℕ) : Prop where
  margin : Margin A m C B L₀
  runs : Runs X G s U A 1
  nested : G.Nested s U
  root : P ⊆ G.roots s U
  nonempty : P.Nonempty
  gauge : Gauge X G s U P L₀ φ
  greedy : Greedy X G s U P C φ Λ n
  localBound : ∀ j < n, ∀ r : Span, r.inside (Λ.piece j) → r.good →
    Budget X (G.reset P (X.height r P)) r U A.precision B (L₀^3)

def PieceBudget : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (m C B L₀ : ℝ) (k₀ n : ℕ) (φ : ℕ → ℝ),
    Margin A m C B L₀ → Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A →
    Loss.steps A.width ≤ n → Through d I J K O A C (U.card-1) →
    LowerRank d I J K O A m C U.card k₀ n →
    LowerDepth d I J K O A C U.card k₀ (U \ P).card →
    Runs X G s U A 1 → G.Nested s U → P ⊆ G.roots s U → P.Nonempty →
    X.Rank G s U k₀ → Gauge X G s U P L₀ φ →
    ∃ Λ N, Pieces X G s U P A m C B L₀ φ Λ N ∧
      (∀ j < N, ∀ r : Span, r.inside (Λ.piece j) → r.good →
        max (X.cost r) 0 ≤ X.costBound G (Λ.piece j) U P A.precision B) ∧
      ∃ H, Division X G H s U 1 ∧
        H.sum s U ≤ L₀^3 * (B * (∑ j ∈ range N, X.basic G (Λ.piece j) U P A.precision)
          + X.cost s)

end VASS.Ordinary.Travel.Pricing
