import Statements.ReadingBlock
import Statements.QuietPayment

/-! A single family of prices independent of the ambient dimension.
Only a successful test with a mixed, unplaced net movement requires
the polar payment. Its face width can use the current size. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

def PolarPayment : Prop :=
  ∀ b a t, ∃ f g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U K : ℕ),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 3 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    let M := selectionCost a 3 1 L
    1 ≤ K → K ≤ M → (∀ D, PhysicalRetention G C P D K) →
    VisitTest G C P (fun v => selectionCost a r 1 (L+s+v)) →
    ∀ (D : ℕ) (A : ℝ) (R : ℕ → ℕ) (p q : ℕ),
      1 ≤ D → D ≤ selectionCost t 3 1 L → 0 ≤ A → Monotone R → p ≤ q →
      s ≤ R p → R q ≤ h →
      let e := elementary g n + 1
      let μ := fun v => selectionCost f r e (L+s+v)
      Alphabet.OnUnplaced P G C H (J \ C.waiting) L M A (A/D) μ R p q e

def FloorPayment : Prop :=
  ∀ b a, ∃ f g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U K : ℕ),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 3 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    let M := selectionCost a 3 1 L
    1 ≤ K → K ≤ M → (∀ D, PhysicalRetention G C P D K) →
    VisitTest G C P (fun v => selectionCost a r 1 (L+s+v)) →
    ∀ (R : ℕ → ℕ) (p q : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let e := elementary g n + 1
    let μ := fun v => selectionCost f r e (L+s+v)
    let T := J \ C.waiting
    ∀ (i j : ℕ) (x : Stock d) (cs : List (Visit d P)) (A : ℝ),
      Visits G C i j cs → PoolsAt G C cs → cs.length ≤ L+1 → x ∈ silentSpace H C.waiting →
      Ledger.Paid T x (moves cs) →
      0 ≤ A → Ledger.Floor T x (moves cs) A → travel T (moves cs) ≤ M*A →
      Alphabet.Ask G C T x i j cs μ R p q e

end VASS.Ordinary.Raw.Terminal.Outer
