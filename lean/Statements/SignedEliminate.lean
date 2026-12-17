import Statements.Eliminate

/-!
Deleting one counter after storing a signed linear reading. A
positive coefficient on the deleted counter and nonpositive
coefficients on the others let the stored reading enforce its
nonnegativity.
-/

namespace VASS.Ordinary.Eliminate

open Store

variable {d : ℕ}

def DropPrice (f : Row d) (i : Fin d) : Prop :=
  0 < f i ∧ ∀ j, j ≠ i → f j ≤ 0

def signedRemove (i : Fin (d+1)) (f : Row (d+1)) (B : ℕ)
    (A : Instance (d+1)) : Instance d :=
  let H := liftInstance A f B
  ⟨dropConfig i H.source, dropConfig i H.target, (H.graph.filter (legal B)).map (dropArc i)⟩

/-- Every cut lies in the nonnegative half of the signed store. -/
def SignedBox (G : List (Arc d)) (f : Row d) (B : ℕ) (x : Config d) (w : List (Arc d)) :=
  ∀ u v y, w = u ++ v → Run G x u y →
    0 ≤ Linear.read f y.stock ∧ (Linear.read f y.stock).natAbs ≤ B

end VASS.Ordinary.Eliminate

namespace VASS.Ordinary

open Eliminate

/-- A successful run has an elementary-bounded nonnegative reading of
an integer row with one positive coefficient. -/
def oddSignedShallow (c d : ℕ) (A : Instance d) :=
  7 ≤ d ∧ d % 2 = 1 ∧
    (Reachable A → ∃ i f w, DropPrice f i ∧ Run A.graph A.source w A.target ∧
      SignedBox A.graph f (elementary c A.size) A.source w)

end VASS.Ordinary
