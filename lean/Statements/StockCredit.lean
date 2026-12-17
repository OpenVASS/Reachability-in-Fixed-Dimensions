import Statements.TestRedemption
import Statements.OmitTests

/-! OT Lemma 1. The limited exchanges require a buffer up to the paying pool.
A free draw and its replacement agree on the older tests. Different pieces
may keep different subsets of those tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Linear Linear.Ordered Linear.Grouping Linear.Ledger

noncomputable def reserveCost {d : ℕ} (D R : Finset (Fin d)) (u v : List (Stock d)) :=
  mask (D \ R) (expense u + expense v)

/-- The free exchanges are f,g and the limited ones are u,v. -/
structure Receipt {d : ℕ} (H : Space d) (D R : Finset (Fin d))
    (p q f g u v : List (Stock d)) : Prop where
  subset : R ⊆ D
  free : Exchanges H D f g
  limited : Exchanges H R u v
  balance : Preserves (p++(f++u)) (q++(g++v))

/-- A sequence of pending payments. The next piece uses the nominal stock
from the old word. Its own buffer is charged only through that piece and
until the outstanding correction is settled. -/
inductive Clients {d : ℕ} (H : Space d) (D : Finset (Fin d)) :
    Stock d → List (Stock d) → List (Stock d) → Stock d → ℝ →
    List (Stock d) → List (Stock d) → Prop
  | nil (x) : (∀ i ∈ D, 0 ≤ x i) → Clients H D x [] [] 0 0 [] []
  | cons {R x p q f g u v p' q' c α s t} :
      Receipt H D R p q f g u v → Paid R x q → FreeOrder (D \ R) x p →
      Clients H D (x+p.sum) p' q' c α s t →
      Clients H D x (p++p') (q++q') (reserveCost D R u v+c)
        (travel Finset.univ u + travel Finset.univ v + α) ((f++u)++s) ((g++v)++t)

def StockCredit : Prop :=
  ∀ {d : ℕ} (H : Space d) (D : Finset (Fin d)) (x : Stock d)
    (p q : List (Stock d)) (c : Stock d) (α : ℝ) (u v : List (Stock d)),
    Clients H D x p q c α u v →
      0 ≤ c ∧ mass Finset.univ c ≤ α ∧
      (∀ i ∈ D, |q.sum i - p.sum i| ≤ c i ∧ expense q i ≤ expense p i + c i) ∧
      Paid D (x+c) q ∧
      ∀ (a r : List (Stock d)) (y : Stock d),
        Preserves a (r++u) → (∀ i ∈ D, (x+c) i ≤ y i) →
        (∀ i ∈ D, 0 ≤ (y+(p++a).sum) i) →
        let m := q++[(r++v).sum]
        Paid D y m ∧ Preserves (p++a) m

end VASS.Ordinary.Raw.Terminal.Redemption
