import Statements.Bounded
import Statements.StoredInstance

/-!
A physical counter stored in finite control can be removed entirely.
For the signed product the stored coordinate must remain nonnegative.
-/

namespace VASS.Ordinary

namespace Eliminate

variable {d : ℕ}

def unit (i : Fin d) : Row d := fun j => if j = i then 1 else 0

def dropConfig (i : Fin (d+1)) (x : Config (d+1)) : Config d :=
  ⟨x.pc,fun j => x.stock (i.succAbove j)⟩

def dropArc (i : Fin (d+1)) (a : Arc (d+1)) : Arc d :=
  ⟨a.src,a.dst,fun j => a.change (i.succAbove j)⟩

def legal (B : ℕ) (a : Arc d) : Bool :=
  decide (0 ≤ Store.value B a.src ∧ 0 ≤ Store.value B a.dst)

def remove (i : Fin (d+1)) (B : ℕ) (A : Instance (d+1)) : Instance d :=
  let H := Store.liftInstance A (unit i) B
  ⟨dropConfig i H.source,dropConfig i H.target,(H.graph.filter (legal B)).map (dropArc i)⟩

def BoundedRun {d : ℕ} (A : Instance d) (i : Fin d) (B n : ℕ) :=
  ∃ w, Run A.graph A.source w A.target ∧ w.length ≤ n ∧
    ∀ u v y, w = u ++ v → Run A.graph A.source u y → y.stock i ≤ B

def CutoffEquivalence : Prop :=
  ∀ {d : ℕ} (A : Instance (d+1)) (i : Fin (d+1)) (B : ℕ),
    A.source.stock i ≤ B → A.target.stock i ≤ B →
    ∀ n, Short (remove i B A) n ↔ BoundedRun A i B n

def Exact : Prop :=
  ∀ {d : ℕ} (A : Instance (d+1)) (i : Fin (d+1)) (B : ℕ),
    A.source.stock i ≤ B → A.target.stock i ≤ B →
    (∀ u v y, Run A.graph A.source u y → Run A.graph y v A.target → y.stock i ≤ B) →
    let H := remove i B A
    (Reachable H ↔ Reachable A) ∧ (∀ n, Short H n ↔ Short A n) ∧
    H.size ≤ (2*B+1)*(A.size+2*(A.graph.length+1)*(B.size+1))

def ControlledReduction : Prop :=
  ∃ c b, ∀ {d : ℕ} (A : Instance (d+1)) (i : Fin (d+1)), Controlled A.graph i →
    let H := remove i (elementary c A.size) A
    (Reachable H ↔ Reachable A) ∧ (∀ n, Short H n ↔ Short A n) ∧
    H.size ≤ elementary b A.size

end Eliminate

/-- It suffices that some successful traversal remains in the interval
on one counter. The other successful traversals may be unbounded. -/
def oddShallow (c d : ℕ) (A : Instance d) :=
  7 ≤ d ∧ d % 2 = 1 ∧
    (Reachable A → ∃ i n, Eliminate.BoundedRun A i (elementary c A.size) n)

def OddShallowBound := ∀ c, WitnessBound (oddShallow c) floorIndex

def oddControlled (d : ℕ) (A : Instance d) :=
  7 ≤ d ∧ d % 2 = 1 ∧ ∃ i, Controlled A.graph i

def OddControlledBound := WitnessBound oddControlled floorIndex

end VASS.Ordinary
