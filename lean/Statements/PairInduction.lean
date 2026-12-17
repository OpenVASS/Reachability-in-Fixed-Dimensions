import Statements.RankPass
import Statements.Search

/-! A uniform induction over adjacent pairs of ranks. The local
hypothesis is a simultaneous scan at the predecessor index. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

def InternalPass : Prop :=
  ∀ a, ∃ c, ∀ r k t, 2 ≤ k → Paced false r k a → Lower r k t →
    Carry (r+2) (fun L => cutoff (k+1) c (max L t))

def TopPass : Prop :=
  ∀ a, ∃ c, ∀ r k t, 2 ≤ k → Paced true r k a → Lower r k t →
    ∀ {d L : ℕ} {s : Chain d}, d = r+2 → s.Problem L → s.Closed (cutoff (k+1) c (max L t))

def PairedScans : Prop :=
  ∃ a, ∀ k, 3 ≤ k → Paced false (2*k) k a ∧ Paced true (2*k) k a

def PairedConclusion : Prop :=
  PairedScans → EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
