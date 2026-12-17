import Statements.ResidueStops

/-! Construct the scanned side of a terminal interval after the
scale is chosen. The ceiling U only occurs in the old stock plan.
The new checks are clipped to the budget at scale S. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

variable {I : Type} {R : I → Site d} {C : CheckList d} {H N X : ℕ} {α : Stock d}
  {Z : MovementPlan d} {cs : List (Chunk d)} {m : List (MovementPlan d)}
  {l : List (Slice d)} {P : Slice d}

def ContainsSites (R : I → Site d) (t : List (Site d)) :=
  ∀ Y ∈ t, ∃ i, R i = Y

def SideProposal : Prop :=
  ∀ {I : Type} {d : ℕ} (G : List (Arc d)) (J W : Finset (Fin d))
    (R : I → Site d) (x y : Config d) (w : List (Arc d))
    (cs : List (Chunk d)) (m : List (MovementPlan d))
    (s h U L B N H S D : ℕ), W ⊆ J → d ≤ s → d*B ≤ s → 0 < D →
    G.length * D^d ≤ s → BoundUpdates G s → s ≤ S → H ≤ h →
    Sweep G s h U W x w y cs → SideStock G J x y cs L B N m →
    ContainsSites R (m.flatMap MovementPlan.sites) →
    ∃ u, SideFit G J W R x w y s H S D N u

end VASS.Ordinary.Raw.Terminal
