import Statements.QuietPayment
import Statements.SpareWord
import Statements.VisitSlices
import Statements.VisitRetention

/-! The remaining selection is on clipped visits whose letters can be
pooled at every interior cut. The same word has a subdivision for any
chosen reserve factor, at linear cost in that factor. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

def SpareBudget {d P : ℕ} (S : Space d) (T : Finset (Fin d)) (M : ℕ)
    (x : Stock d) (cs : List (Visit d P)) :=
  (∃ A : ℝ, 0 ≤ A ∧ Ledger.Floor T x (moves cs) A ∧ travel T (moves cs) ≤ M*A) ∧
  ∀ t : ℕ, 1 ≤ t → SpareWord S T t (M*t) x cs

def SparePayment (d r : ℕ) : Prop :=
  ∀ b a, ∃ f g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U K : ℕ),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 3 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    let M := selectionCost a 3 1 L
    1 ≤ K → K ≤ M → (∀ D, Retention G C P D K) →
    VisitTest G C P (fun v => selectionCost a r 1 (L+s+v)) →
    ∀ (R : ℕ → ℕ) (p q : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let e := elementary g n + 1
    let μ := fun v => selectionCost f r e (L+s+v)
    let T := J \ C.waiting
    ∀ (i j : ℕ) (x : Stock d) (cs : List (Visit d P)),
      Visits G C i j cs → PoolsAt G C cs → cs.length ≤ L+1 → x ∈ silentSpace H C.waiting →
      Ledger.Paid T x (moves cs) → SpareBudget (silentSpace H C.waiting) T M x cs →
      Alphabet.Ask G C T x i j cs μ R p q e

end VASS.Ordinary.Raw.Terminal.Outer
