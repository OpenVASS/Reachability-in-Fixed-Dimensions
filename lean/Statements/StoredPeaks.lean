import Statements.StoredChunk

/-! Exact peak sites for the crossing construction. This strengthened
conclusion permits both storage projection and restoration of inactive
guards after a selection. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}

def PeakCrossing : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L s h U r B T : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    A.Good G s h U → 2 ≤ r → Crosses G H A r B T →
    let M := selectionCost c r 1 (L+s+B)
    let E := selectionCost c r 1 (L+s+B+U)
    ∃ t, AtPeaks G A M T 0 A.word.length t ∧ t.length ≤ M ∧ Matched A.word E t

end VASS.Ordinary.Raw.Terminal
