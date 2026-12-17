import Statements.WindowCost

/-! WA C.8–C.9. Reverse a track on a fixed interval, negate
all shared prices and copy maps and interchange the endpoint
stocks. Cut dates reflect between times. -/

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

def Span.back (s : Span) (t : ℕ) :=
  if t ∈ s.times then s.lo + s.last - t else t

def Span.edge (s : Span) (t : ℕ) :=
  if t ∈ s.links then s.lo + s.last - (t+1) else t

def Layout.reverse (G : Layout O) (s : Span) : Layout O :=
  ⟨fun i t => G.cut i (s.edge t),fun i t => G.peak i (s.back t)⟩

def Track.reverse (X : Track d I J K O) (s : Span) : Track d I J K O :=
  fun t => (X (s.back t)).reverse

def TrackReversal : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b : ℝ) (k₀ : ℕ), Runs X G s U A b → G.Nested s U → P ⊆ G.roots s U →
    let Y := X.reverse s
    let H := G.reverse s
    Runs Y H s U A b ∧ H.Nested s U ∧ P ⊆ H.roots s U ∧
    (X.Rank G s U k₀ → Y.Rank H s U k₀) ∧
    Y.start s P = X.finish s P ∧ Y.finish s P = X.start s P ∧
    Y.cost s = X.cost s ∧ (∀ V ⊆ U, Y.bill H s V A.precision = X.bill G s V A.precision) ∧
    ∀ C, Control Y H s U A.precision C → Control X G s U A.precision C

end VASS.Ordinary.Travel.Pricing
