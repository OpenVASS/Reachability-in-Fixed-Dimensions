import Statements.ReadingFloor
import Statements.ReadingScale
import Statements.FaceCut
import Statements.PaidSections

/-! Scale data for a repeated low face. The numerical parameters
use the current size, independently of the number of scale tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

def floorFactor (z d L : ℕ) := 2*(elementary z (d+L)+1)

def peakFactor (B F : ℕ) := B*(B*F+1)

def totalFee (d K n F : ℕ) := requestCost d K n + F + F

def SectionScale (d n K D M B F : ℕ) (A α : ℝ) (s : ℕ → ℝ) :=
  Tuning d D M (peakFactor B F) (totalFee d K n F) A α s

structure SectionTerms {d P : ℕ} (T S J : Finset (Fin d)) (x y : Stock d)
    (vs : List (Visit d P)) (n K B F : ℕ) (α γ : ℝ) : Prop where
  room : ∀ i ∈ T \ S,
    ((↑(requestCost d K n + F : ℕ) : ℝ) + F)*γ + α*y i ≤ x i ∧
    2*(((↑(requestCost d K n + F : ℕ) : ℝ) + F)*γ) + α*y i ≤ y i
  peaks : ∀ i ∈ S \ J, ∃ ws, ws <+: vs ∧
    B * (B*(F:ℝ)+1)*γ ≤ α * (y+(moves ws).sum) i

def SectionBound : Prop :=
  ∃ z, ∀ {d P a b L M n K B F j : ℕ} (G : List (Arc d)) (C : Chunk d)
    (H : Space d) (T S J : Finset (Fin d)) (x : Stock d) (us vs : List (Visit d P))
    (A α : ℝ) (s : ℕ → ℝ),
    let U := silentSpace H C.waiting
    let D := floorFactor z d L
    let y := x+(moves us).sum
    cycleSpace G ≤ H → SmallSpace H L → Visits G C a b (us++vs) →
    Y0 U T L M A (s 0) x (us++vs) → Ledger.Paid T x (moves (us++vs)) →
    SectionScale d n K D M B F A α s → j < d →
    LowFace U T S x (s 0) → LowFace U T S y (s 0) →
    Future (S \ J) y vs (s (j+1)) → SectionTerms T S J x y vs n K B F α (s j)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
