import Statements.Aligned
import Statements.Strip

/-! A bounded integral multiple of the combined displacement of a
small group of cycles has a single closed representative. Its root
must be visited by the given base, and it can be different from p. -/

namespace VASS.Ordinary.Raw.Plane

variable {d : ℕ}

def Root (G a : List (Arc d)) (p : ℕ) (c : List (Arc d)) :=
  ∃ r, r ∈ a.map Arc.src ++ [p] ∧ Walk G r c r

def Multiple (G a : List (Arc d)) (p B : ℕ) (cs : List (List (Arc d))) :=
  ∃ m c, 0 < m ∧ m ≤ B ∧ Root G a p c ∧ c.length ≤ B ∧
    ∀ i, effect c i = (m : ℤ) * effect cs.flatten i

def PlanarMultiple : Prop :=
  ∃ b, ∀ {d : ℕ} (G a : List (Arc d)) (p : ℕ) (cs : List (List (Arc d))) (L : ℕ),
    G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 2 → Walk G p a p →
    a.length ≤ L → Batch G a L cs → Multiple G a p (elementary b L) cs

end VASS.Ordinary.Raw.Plane
