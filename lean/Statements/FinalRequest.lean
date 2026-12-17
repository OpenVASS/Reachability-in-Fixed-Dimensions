import Statements.PhysicalRequest
import Statements.SplitRequest

/-! A small final request may include every tested row even when
only some of the intermediate rows are kept exact. In particular
the retained exit can dominate the original exit. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L E : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t : List (Stock d)}
    {C : Visit d P} {cs ds : List (Visit d P)} {α : ℝ}

def FinalRequest : Prop :=
  ∀ {d P : ℕ} (G : List (Arc d)) (A : Chunk d) (T R : Finset (Fin d)) (K : ℕ),
    1 ≤ K → PhysicalRetention G A P T K → R ⊆ T →
    ∀ (a b : ℕ) (cs : List (Visit d P)) (x : Stock d) (α : ℝ) (w : Stock d),
      Visits G A a b cs → Ledger.Paid T x (moves cs) → 0 ≤ α → Ceiling R x cs α →
      Request T R (x+(moves cs).sum) w → mass T w ≤ α →
      let H := requestCost d K cs.length
      ∃ y, Request T R x y ∧ mass T y ≤ H * α ∧
        ∀ z, (∀ i ∈ T, y i ≤ z i) →
          ∃ ds r, Visits G A a b ds ∧ Changes R cs ds r ∧ Ledger.Paid T z (moves ds) ∧
            Regular T K z ds ∧ 16 * travel Finset.univ (moves ds) ≤ H * α ∧
            (∀ i ∈ T, w i ≤ (z+(moves ds).sum) i) ∧
            ∀ k, Preserves (moves (cs.take k)) (moves (ds.take k) ++ r.take k)

def FinalSplit : Prop :=
  ∃ c, ∀ {d P n a b K : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T R : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (α : ℝ),
    let E := elementary c (d+n+columnBound d P)
    1 ≤ K → PhysicalRetention G A P T K → R ⊆ T → Visits G A a b cs → cs.length ≤ n →
    Ledger.Paid T x (moves cs) → 0 ≤ α → Ceiling R x cs α → mass T x ≤ α →
    mass T (x+(moves cs).sum) ≤ α →
    ∃ ds p q r, SplitPlan G A T R n K E a b x α cs ds p q r ∧
      (∀ i ∈ T, (moves cs).sum i ≤ (moves ds).sum i) ∧
      (∀ i ∈ T, q.sum i ≤ 0)

end VASS.Ordinary.Raw.Terminal.Retain
