import Statements.Partition
import Statements.Reserves

/-! OP with the original endpoint expressions. At a designation the
two endpoint tests need only hold up to error, so their values can
be negative. The balances use these same, unmodified readings. -/

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d : ℕ} {s c : I → ℕ}
    [Fintype X] (F : Family I X J T U d s c)

structure Nominal (w : X → ℝ) (n : (i : I) → Fin (s i) → Fin (c i) → ℝ)
    (z : (i : I) → Fin (s i+1) → Stock d) (R : ℝ) (E : I → ℝ) : Prop where
  nonneg : 0 ≤ R
  inputs : ∀ x, 0 ≤ w x
  equations : ∀ j, |evaluate (F.L j) w| ≤ R
  marks : ∀ t, 0 ≤ evaluate (F.mark t) w
  errors : ∀ i, 0 ≤ E i
  sides : ∀ i t, -E i ≤ evaluate ((F.part i).O t) w
  counts : ∀ i k a, 0 ≤ n i k a
  start : ∀ i, z i 0 = project (F.part i).left w
  finish : ∀ i, z i (Fin.last (s i)) = project (F.part i).right w
  lower : ∀ i k j, -E i ≤ z i k j
  internal : ∀ i k, k ≠ 0 → k ≠ Fin.last (s i) → ∀ j, 0 ≤ z i k j
  balances : ∀ i k j, |defect (z i) ((F.part i).gain (n i)) k j| ≤ E i

def readingFactor (d s D M : ℕ) :=
  let B := dualSize D D D M
  (D+D)*B + (D*B)*(1+(s+1)*(d*M))

def nominalCap (d s D M : ℕ) (R E : ℝ) :=
  (readingFactor d s D M : ℝ) * (R+3*E) +
  (d*priceSize D (dualSize D D D M) M : ℕ) * E

variable [Fintype I] [Fintype J] [Fintype T] [∀ i, Fintype (U i)]

def Outcome (M : ℕ) (w : X → ℝ) (n : (i : I) → Fin (s i) → Fin (c i) → ℝ)
    (z : (i : I) → Fin (s i+1) → Stock d) (R : ℝ) (E : I → ℝ) :=
  let D := 2*F.extent
  (∃ t, evaluate (F.mark t) w ≤ exteriorBound
    (Fintype.card X) (Fintype.card J) (Fintype.card T) M R) ∨
  F.Solves Finset.univ (solutionBound D M) ∨
  ∃ i rows, Report ((F.part i).interval (n i) (z i)) rows
    (priceSize D (dualSize D D D M) M) (nominalCap d (s i) D M R (E i))

def OrderedPrices : Prop :=
  ∀ {I X J T : Type} {U : I → Type} [Fintype I] [Fintype X] [Fintype J] [Fintype T]
    [∀ i, Fintype (U i)] {d : ℕ} {s c : I → ℕ} (F : Family I X J T U d s c)
    (M : ℕ) (w : X → ℝ) (n : (i : I) → Fin (s i) → Fin (c i) → ℝ)
    (z : (i : I) → Fin (s i+1) → Stock d) (R : ℝ) (E : I → ℝ),
    F.Valid M → F.Initialize → F.Partitioned → F.Nominal w n z R E → F.Outcome M w n z R E

def TravelPrices : Prop :=
  ∀ {I X J T : Type} {U : I → Type} [Fintype I] [Fintype X] [Fintype J] [Fintype T]
    [∀ i, Fintype (U i)] {d : ℕ} {s c : I → ℕ} (F : Family I X J T U d s c)
    (M : ℕ) (w : X → ℝ) (n : (i : I) → Fin (s i) → Fin (c i) → ℝ)
    (z : (i : I) → Fin (s i+1) → Stock d) (R : ℝ) (E : I → ℝ),
    F.Valid M → F.SideLists → F.Partitioned → F.Nominal w n z R E → F.Outcome M w n z R E

end VASS.Linear.Ordered.Family
