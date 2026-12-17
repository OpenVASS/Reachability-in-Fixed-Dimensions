import Statements.RankSelection
import Statements.VisitPlan

/-! FL Theorem 1. The threshold and the number of exceptional intervals
are independent of the number of positions, the bases and the initial stock.
Both endpoints are fixed on the tested sites. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer.RankSelection

variable {d n P : ℕ}

def reading (R : Finset (Fin d)) (x : Stock d) (f : Fin n → Stock d) (t : ℕ) :=
  mass R (x + ((List.ofFn f).take t).sum)

def ShortOffers (S : Positions d n P) (D : ℕ) :=
  ∀ j, ∃ G' : List (Arc d), G' ⊆ S.graph ∧ G'.length ≤ D ∧
    S.offers j = Travel.Offers G' S.guard (S.base j).pc (marking (S.base j))

def Alternative (S : Positions d n P) (T : Finset (Fin d)) (x : Stock d)
    (f : Fin n → Stock d) :=
  (∀ j, S.offers j (f j)) ∧ Budget S.letter (List.ofFn S.old) (List.ofFn f) ∧
    Paid T x (List.ofFn f) ∧ ∀ i ∈ T, (List.ofFn f).sum i = (List.ofFn S.old).sum i

def ForcedLows : Prop :=
  ∃ c, 1 ≤ c ∧ ∀ {d n P D m : ℕ} (S : Positions d n P) (V : Space d)
    (T R : Finset (Fin d)) (x : Stock d) (s : ℝ) (a b : Fin m → ℕ),
    d ≤ D → P ≤ D → S.Valid → BoundUpdates S.graph D → ShortOffers S D →
    SmallKernel V D → (∀ j z, S.offers j z → z ∈ V) →
    R ⊆ T → rankOn V R = rankOn V T → Paid T x (List.ofFn S.old) → 0 < s →
    (∀ i, a i ≤ b i ∧ b i ≤ n) →
    (∀ i j, i < j → ∃ t, b i < t ∧ t < a j ∧ s ≤ reading R x S.old t) →
    let K := selectionCost c 3 1 D
    K < m → ∃ i f, Alternative S T x f ∧ ∀ t, a i ≤ t → t ≤ b i →
      s ≤ K * reading R x f t

end VASS.Ordinary.Raw.Terminal.Redemption.FL
