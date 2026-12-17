import Statements.PhysicalRequest
import Statements.SplitResidual

/-! GP §2. Keep the original order for the two classes of residuals.
The small class restores every boundary on the exact rows. The large
class has zero total projection on the retained tests. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

def smallFee (d n K E : ℕ) := E * (2+requestCost d K n)

structure SplitPlan (G : List (Arc d)) (A : Chunk d) (T R : Finset (Fin d))
    (n K E a b : ℕ) (x : Stock d) (α : ℝ) (cs ds : List (Visit d P))
    (p q r : List (Stock d)) : Prop where
  visits : Visits G A a b ds
  changes : Changes R cs ds p
  paid : Ledger.Paid T x (moves ds)
  regular : Regular T K x ds
  split : ResidualSplit Visit.letter Letter.generates T R cs p q r E
  movement : travel Finset.univ (moves ds) ≤ requestCost d K n * α
  small : travel Finset.univ q ≤ smallFee d n K E * α
  account : Preserves (moves cs) ((moves ds++q)++r)
  boundary : ∀ k, ∀ i ∈ R,
    (moves (cs.take k)).sum i = (moves (ds.take k)).sum i + (q.take k).sum i
  supply : ∀ k, ∀ i ∈ R,
    0 ≤ x i + (moves (ds.take k)).sum i + (q.take k).sum i

def SplitRequest : Prop :=
  ∃ c, ∀ {d P n a b K : ℕ} (G : List (Arc d)) (A : Chunk d)
    (T R : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (α : ℝ),
    let E := elementary c (d+n+columnBound d P)
    1 ≤ K → PhysicalRetention G A P T K → R ⊆ T → Visits G A a b cs → cs.length ≤ n →
    Ledger.Paid T x (moves cs) → 0 ≤ α → Ceiling R x cs α → mass T x ≤ α →
    mass T (x+(moves cs).sum) ≤ α →
    ∃ ds p q r, SplitPlan G A T R n K E a b x α cs ds p q r

end VASS.Ordinary.Raw.Terminal.Retain
