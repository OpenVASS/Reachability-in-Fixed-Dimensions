import Statements.ProjectionRanks

/-! RP Lemma 1. The linear factor for a walk without a strict
self-cover on W does not depend on its length or entrance. All
controls of the walk may be used, with arbitrary repetitions. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}

def StrictGain (W : Finset (Fin d)) (v : List (Arc d)) :=
  (∀ i ∈ W, 0 ≤ effect v i) ∧ ∃ j ∈ W, 0 < effect v j

def StrictCover (G : List (Arc d)) (W : Finset (Fin d)) (p : ℕ) (w : List (Arc d)) :=
  ∃ u v t r, w = u ++ v ++ t ∧ Walk G p u r ∧ Walk G r v r ∧ StrictGain W v

def RankTwoHeight : Prop :=
  ∃ b, ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
    (x : Row d) (w : List (Arc d)) (L V A : ℕ),
    G.length ≤ L → BoundUpdates G V → rankOn (cycleSpace G) W ≤ 2 →
    Walk G p w q → Legal W x w → (∀ i ∈ W, x i ≤ A) →
    ¬StrictCover G W p w → Travel.Below W x w ((1+A) * elementary b (d+L+V))

end VASS.Ordinary.Raw.Terminal
