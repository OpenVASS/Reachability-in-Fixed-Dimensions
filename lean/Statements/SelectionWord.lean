import Statements.SelectionVisits
import Statements.LicensedStops

/-! A cut in a word of strongly connected visits. Some rows stay
bounded through the preceding prefix. All rows have had a peak by
the end of the chosen visit. No bound on the number of visits inside
the prefix or suffix is needed in the iteration count. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

def Crosses (G : List (Arc d)) (H : Space d) (A : Chunk d) (r B T : ℕ) :=
  ∃ (u v : List (Arc d)) (J : Journey d) (F : Finset (Fin d)),
    A.word = (u ++ J.word) ++ v ∧ Run G A.start u J.start ∧ Slot G J ∧
    F ⊆ A.waiting ∧ Travel.Below F (marking A.start) u B ∧
    rankOn H A.waiting ≤ r + rankOn H F ∧
    ∀ i ∈ A.waiting, Reaches (marking A.start) (u ++ J.word) i T

def SelectionWord : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L s h U r B T : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    A.Good G s h U → 2 ≤ r → T ≤ h → Crosses G H A r B T →
    let M := selectionCost c r 1 (L+s+B)
    let E := selectionCost c r 1 (L+s+B+U)
    ∃ t, Licensed G A M T t ∧ t.length ≤ M ∧ Matched A.word E t

end VASS.Ordinary.Raw.Terminal
