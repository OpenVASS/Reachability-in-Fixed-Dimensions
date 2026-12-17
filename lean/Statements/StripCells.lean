import Statements.PrivateStore
import Statements.VisitSlices

/-! HD §3 on a single original component visit. The capacity may
depend on T. Either the original letter size suffices on the stored
interval or there are few visits, independently of T. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

def OnSlot {d : ℕ} (G : List (Arc d)) (A : Chunk d) (a b : ℕ) :=
  ∃ J u v, Slot G J ∧ Run G A.start u J.start ∧
    A.word = (u ++ J.word) ++ v ∧ a = u.length ∧ b = u.length + J.word.length

def Pooled {d : ℕ} (G : List (Arc d)) (A : Chunk d) (a b P n : ℕ) :=
  ∃ cs : List (Visit d P), Visits G A a (b+1) cs ∧ cs.length ≤ n ∧ PoolsAt G A cs

def StripCells : Prop :=
  ∃ c, ∀ {d a b T L : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d) (i : Fin d),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H → Responsive A.waiting H →
    OnSlot G A a b →
    i ∈ Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take b) →
    ∃ B K C, PrivateStore G A H i b B K C ∧ BoundUpdates K L ∧
      K.length ≤ (T+1)*elementary c L ∧
      (Pooled K C a b L (K.length+1) ∨ Pooled K C a b (L+K.length) (elementary c L))

end VASS.Ordinary.Raw.Terminal.Outer
