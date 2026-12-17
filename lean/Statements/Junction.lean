import Statements.Strip

/-! A shallow portion of a planar run. Only the sources of the
steps need to be shallow. The last control may be the first deep hit. -/

namespace VASS.Ordinary.Raw.Plane

variable {d : ℕ}

def Low (G : List (Arc d)) (B : ℕ) (x : Config d) :=
  ∃ i, Live G i ∧ x.stock i < B

def Shallow (G : List (Arc d)) (B : ℕ) (x : Config d) (w : List (Arc d)) :=
  ∀ u v y, w = u ++ v → v ≠ [] → Run G x u y → Low G B y

def Junction (G : List (Arc d)) (B : ℕ) (x : Config d) :=
  ∃ i j, Live G i ∧ Live G j ∧ ¬Parallel G i j ∧ x.stock i ≤ B ∧ x.stock j ≤ B

def ShallowScheme : Prop :=
  ∃ c, ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (B L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 2 →
    Run G x w y → ReachControl G y.pc x.pc → Shallow G B x w →
    Flat G x y (elementary c (L+B))

end VASS.Ordinary.Raw.Plane
