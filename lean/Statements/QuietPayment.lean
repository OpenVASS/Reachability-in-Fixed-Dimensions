import Statements.RoomPayment
import Statements.PaidAlphabet

/-! A small total variation in relation to the opening, together with the
uniform stock floor on regular words, will allow rank loss on each piece. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain

def Quiet {d P : ℕ} (T : Finset (Fin d)) (n K D : ℕ)
    (x : Stock d) (cs : List (Visit d P)) :=
  Regular T K x cs ∧
  ∀ V ∈ cs, travel T V.moves ≤ (K*D + requestCost d K n : ℕ) * mass T x

/-- The local retention constant may depend on the current graph.
The count of scale tests depends only on the entering data. -/
def QuietPayment (d r : ℕ) : Prop :=
  ∀ b c, ∃ f g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 2 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    let T := J \ C.waiting
    ∃ K, 1 ≤ K ∧ Retention G C P T K ∧
    ∀ (R : ℕ → ℕ) (p q : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let D := ratio c d P (L+1) K
    let e := elementary g n + 1
    let μ := fun v => selectionCost f r e (L+s+v)
    ∀ (a b : ℕ) (x : Stock d) (cs : List (Visit d P)),
      Visits G C a b cs → cs.length ≤ L+1 → x ∈ silentSpace H C.waiting →
      Ledger.Paid T x (moves cs) → Quiet T (L+1) K D x cs →
      Alphabet.Ask G C T x a b cs μ R p q e

end VASS.Ordinary.Raw.Terminal.Outer
