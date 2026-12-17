import Statements.LocalControl

/-! WA C.8. A piece is allowed when a root price is slow or when
another site is uncut. Stop each piece at the last allowed endpoint.
Testing one more time forces a rise on every root price and a cut
on every remaining site. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

structure Cuts where
  time : ℕ → ℕ
  sorted : StrictMono time

def Cuts.band (Λ : Cuts) (a j : ℕ) : Span := ⟨Λ.time a,Λ.time j⟩
def Cuts.piece (Λ : Cuts) (a : ℕ) : Span := Λ.band a (a+1)
def Cuts.more (Λ : Cuts) (a : ℕ) : Span := ⟨Λ.time a,Λ.time (a+1)+1⟩

structure Partition (s : Span) (ok : Span → Prop) (Λ : Cuts) (n : ℕ) : Prop where
  cover : Λ.band 0 n = s
  each : ∀ j < n, ok (Λ.piece j)
  maximal : ∀ j, j+1 < n → ¬ok (Λ.more j)

def Allowed [DecidableEq O] (X : Track d I J K O) (G : Layout O)
    (U P : Finset O) (C : ℝ) (φ : ℕ → ℝ) (s : Span) :=
  Slow X s P C φ ∨ (G.roots s (U \ P)).Nonempty

def Greedy [DecidableEq O] (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (C : ℝ) (φ : ℕ → ℝ) (Λ : Cuts) (n : ℕ) :=
  Partition s (Allowed X G U P C φ) Λ n

def GreedyPieces : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b C : ℝ) (φ : ℕ → ℝ), Runs X G s U A b → P ⊆ G.roots s U → P.Nonempty →
    (∀ t ∈ s.times, 0 ≤ φ t) →
    ∃ Λ n, Greedy X G s U P C φ Λ n ∧
      (∑ j ∈ range n, X.bill G (Λ.piece j) (U \ P) A.precision) ≤
        3 * X.bill G s (U \ P) A.precision ∧
      ∀ j, j+1 < n → ∀ i ∈ P, ∃ t ∈ (Λ.more j).times,
        φ t / C^2 < (X (Λ.time (j+1))).price i - (X (Λ.time j)).price i

end VASS.Ordinary.Travel.Pricing
