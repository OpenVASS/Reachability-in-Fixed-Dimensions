import Statements.SelectionRank
import Statements.ReleaseCuts

/-! Reading bounds through all releases of a peak part. A strict
cover drops the projected rank on the rows that remain waiting. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r k X Y : ℕ} {G w u v t : List (Arc d)}
    {W U S : Finset (Fin d)} {x : Row d} {H : Space d} {P : Portion d} {ps : List (Portion d)}

def WithinCuts (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ) (x : Row d)
    (w : List (Arc d)) (B : ℕ) :=
  ∃ U ps, Portions G B p q x w W U ps ∧ ps.length + U.card ≤ W.card+1 ∧
    U ⊆ W ∧ Travel.Below U x w B

def SelectionStore : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
    (x : Row d) (w : List (Arc d)) (L V r X : ℕ),
    G.length ≤ L → BoundUpdates G V → 2 ≤ r →
    d ≤ X → L+1 ≤ X → V ≤ X → L*V ≤ X → c ≤ X →
    Walk G p w q → Legal W x w → (∀ i ∈ W, x i ≤ X) →
    (rankOn (cycleSpace G) W ≤ r → WithinCuts G W p q x w ((F r)^[c] X)) ∧
    (rankOn (cycleSpace G) W ≤ r+1 →
      WithinCuts G W p q x w ((F r)^[c*(L+d+1)] X))

end VASS.Ordinary.Raw.Terminal
