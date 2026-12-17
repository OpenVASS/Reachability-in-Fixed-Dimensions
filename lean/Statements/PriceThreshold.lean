import Statements.SublinearLoss

/-! WA C.6, (C.11)–(C.12). Keep the stock of a root site
only above a threshold. If one site never exceeds the threshold,
the loss on the retained sites uses H at strictly fewer sites. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}

noncomputable def Track.low (X : Track d I J K O) (P : Finset O) (T : ℝ) (t : ℕ) :=
  P.filter fun i => (X t).price i ≤ T

noncomputable def Track.lowIn (X : Track d I J K O) (s : Span) (P : Finset O) (T : ℝ) :=
  pairing (X.low P T s.lo) (X s.lo).price (X s.lo).input

noncomputable def Track.lowOut (X : Track d I J K O) (s : Span) (P : Finset O) (T : ℝ) :=
  pairing (X.low P T s.last) (X s.last).price (X s.last).output

def Track.above (X : Track d I J K O) (s : Span) (P : Finset O) (T : ℝ) :=
  ∀ i ∈ P, T ≤ (X s.lo).price i

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

noncomputable def Track.initial (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (E : ℕ) := X.start s P + X.bill G s (U \ P) E

def HighBelow (d : ℕ) (I J K O : Type) [Fintype I] [Fintype K] [Fintype O]
    [DecidableEq O] (A : Data) (m C : ℝ) (N : ℕ) :=
  ∀ {X : Track d I J K O} {G : Layout O} {s : Span} {U P : Finset O},
    U.card < N → Runs X G s U A m → G.Nested s U →
    P ⊆ G.roots s U → X.above s P 1 →
    -X.cost s ≤ C * X.initial G s U P A.precision

def PriceThreshold : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U P : Finset O) (A : Data)
    (b m C T : ℝ), Runs X G s U A b → G.Nested s U → P ⊆ G.roots s U →
    HighBelow d I J K O A m C U.card → 2*(A.expense:ℝ)+2 ≤ m → b ≤ m → m ≤ T → 0 ≤ C →
    X.above s P (-T) → (X.low P T s.last).Nonempty →
    X.lowOut s P T ≤ X.cost s + X.lowIn s P T +
      T * (C * (X.start s (P \ X.low P T s.lo) + X.bill G s (U \ P) A.precision)
        + X.bill G s (U \ P) A.precision)

end VASS.Ordinary.Travel.Pricing
