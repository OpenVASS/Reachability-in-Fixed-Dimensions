import Statements.Depth
import Statements.Eliminate

/-! Either one counter is small on a successful traversal, or short
paths to common depth can be found from both ends. The two new deep
markings do not yet constitute a path connecting the endpoints. -/

namespace VASS.Ordinary

variable {d : ℕ}

def Arc.reverse (a : Arc d) : Arc d := ⟨a.dst,a.src,fun i => -a.change i⟩

def back (w : List (Arc d)) := w.reverse.map Arc.reverse

namespace Depth

def Both (A : Instance d) (H L : ℕ) :=
  (∃ u z, Run A.graph A.source u z ∧ z.pc = A.target.pc ∧ u.length ≤ L ∧ Deep H z) ∧
  (∃ v z, Run A.graph z v A.target ∧ z.pc = A.source.pc ∧ v.length ≤ L ∧ Deep H z)

def Split : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (H : ℕ), Reachable A →
    let L := elementary c (A.size+H)
    (∃ i n, Eliminate.BoundedRun A i L n) ∨ Both A H L

end Depth
end VASS.Ordinary
