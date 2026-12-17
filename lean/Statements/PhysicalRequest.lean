import Statements.PhysicalRetention
import Statements.RequestStock

/-! GP §2.1. A two-pass request controls the total variation of the
whole replacement on all physical coordinates. Exact exit requests
are needed only on the rows in R. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t : List (Stock d)}
    {C : Visit d P} {cs ds : List (Visit d P)} {α : ℝ}

def PhysicalRequest : Prop :=
  ∀ {d P : ℕ} (G : List (Arc d)) (A : Chunk d) (T R : Finset (Fin d)) (K : ℕ),
    1 ≤ K → PhysicalRetention G A P T K → R ⊆ T →
    ∀ (a b : ℕ) (cs : List (Visit d P)) (x : Stock d) (α : ℝ),
      Visits G A a b cs → Ledger.Paid T x (moves cs) → 0 ≤ α → Ceiling R x cs α →
      let H := requestCost d K cs.length
      ∃ y, Request T R x y ∧ mass T y ≤ H * α ∧
        ∀ z, (∀ i ∈ T, y i ≤ z i) →
          ∃ ds r, Visits G A a b ds ∧ Changes R cs ds r ∧ Ledger.Paid T z (moves ds) ∧
            Regular T K z ds ∧ 16 * travel Finset.univ (moves ds) ≤ H * α ∧
            ∀ k, Preserves (moves (cs.take k)) (moves (ds.take k) ++ r.take k)

end VASS.Ordinary.Raw.Terminal.Retain
