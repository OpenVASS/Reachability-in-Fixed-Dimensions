import Statements.SiteDivision

/-! WA C.4 and C.11. A round prepares one application of Lemma D.
The same uniform bound on coefficients is used across all rounds.
The word and precision bounds enter the power tests separately. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

structure Stage (A : Data) (S : Shorten.Setup) (d i j : ℕ) (m : ℝ) : Prop where
  level : ∃ D, A.level S d i j D
  large : 100 ≤ m
  width : 1+2*(A.width:ℝ) ≤ m
  expense : 2*(A.expense:ℝ)+2 ≤ m
  compare : (A.comparison:ℝ) ≤ m
  rate : (A.rateFactor S:ℝ) ≤ m
  charge : (A.chargeFactor S:ℝ) ≤ m

def Rounds (d i j : ℕ) (m : ℝ) : ℕ → Data → Prop
  | 0, _ => True
  | n+1, A => ∃ S, Stage A S d i j m ∧ Rounds d i j m n (A.next S)

def PriceRounds : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]
    (X : Track d I J K O) (G H : Layout O) (s r : Span) (U V : Finset O) (A : Data)
    (n : ℕ) (m b δ : ℝ), Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A →
    Runs X G s U A b → r.inside s → r.good → Division X G H r U δ → H.Nested r U →
    V ⊆ U → H.fixed r (U \ V) (fun t => (X t).price) → 0 ≤ b → b ≤ δ → 0 < δ →
    ∃ S F, Rounds d (Fintype.card I) (Fintype.card J) m n (A.next S) ∧
      Reduced X H r U A S b F ∧
      (X.refine F).charge H r U V A.precision ≤
        m * X.charge H r U V A.precision + 2*max (X.cost r) 0 / δ ∧
      ∀ t ∈ r.times, ∀ P ⊆ U,
        (X.refine F).rank H r U P t ≤ X.rank G s U P t ∧
        (¬ Close X G s U P t (m*δ) → (X.refine F).rank H r U P t < X.rank G s U P t)

end VASS.Ordinary.Travel.Pricing
