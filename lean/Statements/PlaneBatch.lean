import Statements.NestedCarry
import Statements.PlaneClosure

/-! Top scans for a prescribed plane. All primary jobs are already
removed from the scan. No hypothesis relates physical width to rank. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Pair

def Paced (r k a f b : ℕ) :=
  ∀ {I : Type} [Fintype I] {d v X n z : ℕ} (P : Journey d → Prop) (e : Entry)
    (J : I → Job d) (Q : ℕ → ℕ → Prop),
    d ≤ X → d ≤ n → e.Fits X → e.cap ≤ n →
    Fintype.card I ≤ n → (∀ i, (J i).tier ≠ .original) →
    (∀ i, Good true r v P e X (J i)) →
    let N := scanPrice a k n X
    Stable Q → z ≤ n*n → NestedWindows d f k z X N Q →
    (∃ i, Low (J i).visit (J i).active ((J i).inlet X) ((J i).outlet X) N) ∨
    (∃ i, ((J i).task e X).Drop N) ∨
    ∃ M, X ≤ M ∧ childLimit b k M ≤ N ∧
      NestedWindows d f (k-1) (M*M) M (childLimit b k M)
        (Joint (fun i => (J i).task e X) X N Q)

def Batches : Prop :=
  ∀ b, ∃ f a l, NestedPaced false 4 2 l f b ∧ Paced 4 2 l f b ∧
    ∀ m, 3 ≤ m → NestedPaced false (2*m) m a f b ∧ Paced (2*m) m a f b

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
