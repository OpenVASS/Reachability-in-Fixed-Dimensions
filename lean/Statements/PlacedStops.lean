import Statements.ProjectedPart
import Statements.ResidueStops

/-! Residue controls on a comparison with inserted circuits.
An unhit waiting row has an exact stock at every stop. The check
is clipped only after identifying the old stock and the guard. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d n k p q r L V h s U B E D S T : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W K F : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
  {P : Portion d} {ps : List (Portion d)} {R : List (Arc d) → Site d → Prop}

def GuardedAt (A : Chunk d) (T : ℕ) (u : List (Arc d)) (Y : Site d) :=
  ∀ i ∈ A.waiting, ¬Reaches (marking A.start) u i T →
    i ∈ Y.guard ∧ Y.old i = marking A.start i + effect u i

structure CheckList.Released (C : CheckList d) (G : List (Arc d)) (A : Chunk d)
    (w : List (Arc d)) (t : List (Site d)) (D S T : ℕ) : Prop
    extends C.Printed G A.start w A.finish t D S where
  compare : Relaxed C.graph C.start C.finish A.waiting A.opened
    (marking A.start) (marking A.finish) (bare C.script) T
  preserve : ∀ i, (D : ℤ) ∣ effect (bare C.script) i - effect A.word i
  access : ∀ u j v, C.script = u ++ .stop j :: v → GuardedAt A T (bare u) (C.site j)

def PlacedStops : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (t : List (Site d))
    (s h U L D S T : ℕ), A.Good G s h U → Staged G A L t → 0 < D → T ≤ h →
    ∃ C w, CheckList.Released C G A w t D S T

end VASS.Ordinary.Raw.Terminal
