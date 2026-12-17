import Statements.PriceRounds

/-! WA C.5, inequality (C.9). For every requested gain R the
loss coefficient at variation T is at most T/R once T reaches
a fixed power of R. The exponent depends only on the width. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

def exponent : ℕ → ℕ
  | 0 => 4
  | n+1 => 32 * (exponent n)^2

def steps (p : ℕ) := (p+1)^3

end Loss

def SublinearLoss : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (A : Data)
    (m R T : ℝ), Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width + 1) A →
    Runs X G s U A m → G.Nested s U → G.calm s U X.rate T →
    m ≤ R → R^(Loss.exponent (Loss.steps A.width)) ≤ T →
    -X.cost s ≤ T/R * X.bill G s U A.precision

/-- Individual subdivisions need no nesting assumption. -/
def VariationLoss : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G : Layout O) (s : Span) (U : Finset O) (A : Data)
    (m b R T : ℝ), Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width + 1) A →
    Runs X G s U A b → G.calm s U X.rate T → b ≤ m →
    m ≤ R → (m*R)^(Loss.exponent (Loss.steps A.width)) ≤ T →
    -X.cost s ≤ T/R * X.bill G s U A.precision

end VASS.Ordinary.Travel.Pricing
