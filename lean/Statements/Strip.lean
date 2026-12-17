import Statements.Scheme

/-! Shallow stretches in the planar argument. A low coordinate may
change from step to step. Only its kernel on the cycle space matters. -/

namespace VASS.Ordinary.Raw.Plane

variable {d : ℕ}

def Live (G : List (Arc d)) (i : Fin d) :=
  ∃ c, SimpleCycle G c ∧ effect c i ≠ 0

def Parallel (G : List (Arc d)) (i j : Fin d) :=
  ∀ z ∈ cycleSpace G, z i = 0 → z j = 0

/-- Every edge source admits a low coordinate determining the
specified reading at that control, given the initial marking. -/
def Strip (G : List (Arc d)) (x : Config d) (w : List (Arc d)) (i : Fin d) (B : ℕ) :=
  ∀ u v z, w = u ++ v → v ≠ [] → Run G x u z →
    ∃ j, Parallel G j i ∧ z.stock j < B

def StripBound : Prop :=
  ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (i : Fin d) (B V : ℕ),
    Run G x w y → ReachControl G y.pc x.pc → BoundUpdates G V → Strip G x w i B →
    ∀ u v z, w = u ++ v → Run G x u z →
      ((z.stock i : ℤ) - x.stock i).natAbs ≤ G.length*(d*B)*V

def StripScheme : Prop :=
  ∃ c, ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (i : Fin d) (B L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 2 →
    Run G x w y → ReachControl G y.pc x.pc → Live G i → x.stock i ≤ B →
    Strip G x w i B → Flat G x y (elementary c (L+B))

end VASS.Ordinary.Raw.Plane
