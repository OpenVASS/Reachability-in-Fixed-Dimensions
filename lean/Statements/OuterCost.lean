import Statements.OuterProper

/-! Two scales for the outer rank descent. The count depends on
the entering local bound. Current data pay for the frame sizes and
the component splits used in a lower call. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

namespace Outer

def branches (d P : ℕ) := (2*(P*P)+1)^(d*d) + 4

def current (d l L P n U M R E : ℕ) := d+l+L+P+n+U+M+R+E

end Outer

def OuterCost : Prop :=
  (∃ c, ∀ {d P : ℕ} (C : Finset (Stock d)) (D : ℕ → Finset (Space d)) (H : Space d),
    SpanCatalogue d P C D →
    C.card.choose (dimension H - 1) + 4 ≤ Outer.branches d P ∧
    Outer.branches d P ≤ elementary c (d+P)) ∧
  ∀ a, ∃ c, ∀ d l L P n U M R E,
    let B := Outer.price d l M R E P
    let Q := Outer.cost d L P (L+n*P) B
    let K := L + elementary a (L+U) + Outer.productCost d l M R E P
    let N := elementary c (Outer.current d l L P n U M R E)
    B ≤ N ∧ Q + elementary a (L+U) ≤ N ∧ K ≤ N ∧
      2*(L+1)+2 ≤ N ∧ (2*l+3)*(2*K+1)+2 ≤ N

end VASS.Ordinary.Raw.Terminal
