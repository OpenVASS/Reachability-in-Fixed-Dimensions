import Statements.Committed

/-! Reclaim neutral blocks from the old visit itself. A bound on
the displacement on W enters the cost of a single residual
inventory. It never enters the size of the reusable columns. -/

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered

variable {d n p q K E L M B V T N : ℕ} {G w b : List (Arc d)}
  {W F : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}

def residual (d L V R : ℕ) := L + chunkSize d (R+L*V+L*V)*L

def RecoverBlocks : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
    (w : List (Arc d)) (L V R : ℕ),
    G.length ≤ L → BoundUpdates G V → Walk G p w q →
    (∀ i ∈ W, (effect w i).natAbs ≤ R) →
    ∃ (r : List (Arc d)) (bs : List (List (Arc d))), w.Perm (r++List.flatten bs) ∧ r.length ≤ residual d L V R ∧
      ∀ b ∈ bs, Block G W (blockSize d L V) b

end VASS.Ordinary.Travel
