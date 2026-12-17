import Statements.QuietPayment

/-! The same two cost parameters must work for all ambient dimensions
and all predecessor indices from three onward. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Retain

def UniformQuiet : Prop :=
  ∀ b c, ∃ f g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 3 ≤ r → s ≤ U →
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

def UniformSilent : Prop :=
  ∀ b, ∃ f g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (C : Chunk d) (n L P s h U : ℕ) (m : List (Stock d)) (α : Stock d),
    d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → cycleSpace G ≤ H → SmallSpace H L →
    Supported J H → Responsive J H → 3 ≤ r → s ≤ U →
    Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
    α ∈ silentSpace H C.waiting → OfferedList G C 0 C.word.length m →
    Ledger.Paid (J \ C.waiting) α m →
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → s ≤ R p → R q ≤ h →
    let K := elementary g n + 1
    p + Scan.width d (K+z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      let M := selectionCost f r K (L+s+R x)
      Service G C (J \ C.waiting) α 0 C.word.length M (R y) M m

end VASS.Ordinary.Raw.Terminal.Outer
