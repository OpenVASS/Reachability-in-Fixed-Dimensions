import Statements.NestedBatch
import Statements.Eight

/-! The caller learns the exact shared site bound and ceiling.
Its pending predicate holds at that same pair, before any decision
about the inherited occurrences. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Linear

def ReturnAt {d : ℕ} (P : Journey d → Prop) (s : Chain d)
    (D : ℕ → ℕ → Prop) (L K : ℕ) :=
  ∃ M Y, L ≤ M ∧ M ≤ Y ∧ Y ≤ K ∧ D M K ∧
    ((∀ Z, P Z → Provides Z M Y K) → s.Closed K)

def NestedCarry (r k t f b : ℕ) :=
  ∀ {d L : ℕ} {α : Type} (F : α → Journey d) (v : Tree d α) (D : ℕ → ℕ → Prop),
    v.Input F r L → Stable D →
    let U := childLimit b k (max L t)
    NestedWindows d f (k-1) (L*L) L U D →
    ∃ K ≤ U, ∃ M Y, L ≤ M ∧ M ≤ Y ∧ Y ≤ K ∧ D M K ∧
      ((∀ i ∈ v.items, Provides (F i) M Y K) → (v.body F).Closed K)

def JointDescent : Prop :=
  ∀ a l f b, Carry 4 (elementary b) → NestedPaced false 4 2 l f b →
    ∃ t c, ∀ k, 3 ≤ k →
      (∀ i, 3 ≤ i → i < k → NestedPaced false (2*i) i a f b) →
      NestedPaced true (2*k) k a f b →
      ∀ {d L : ℕ} {s : Chain d}, d = 2*k+2 → s.Problem L →
        s.Closed (cutoff (k+1) c (max L t))

end VASS.Ordinary.Raw.Terminal.Mixed.Pair

namespace VASS.Ordinary

def EvenFromNested : Prop :=
  Raw.Terminal.Outer.FurtherRequests → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
