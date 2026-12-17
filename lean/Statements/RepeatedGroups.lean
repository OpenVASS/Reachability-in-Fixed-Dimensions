import Statements.PackedSupport
import Statements.VisitReadings

/-! RR §4. Labels record which letters occur in a gap
and which thresholds occur at the entrances of its fragments.
The entrance of the next group covers the right endpoint. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Greedy Greedy.Marks

variable {d P : ℕ}

/-- The small tests, band, witnessing subset and comparison data of RR (6). -/
abbrev Kind (d P : ℕ) := Finset (Fin d) × Fin (d+1) × Finset (Fin d) × Mark d P

abbrev trail (w : List (View d P)) := w.map View.item

abbrev GapLabel (d P : ℕ) := Finset (Letter d P) × Finset (Fin d × Fin (d+2))

noncomputable def gapLabel (B : Thresholds) (τ : Kind d P) (g : List (View d P)) :
    GapLabel d P := by
  classical
  exact (((trail g).map Visit.letter).toFinset, Finset.univ.filter
    fun z : Fin d × Fin (d+2) => ∃ Y ∈ g, B.small τ.2.1 z.2 ≤ Y.entry z.1)

def RepeatedGroups : Prop :=
  ∀ {d P k : ℕ} (B : Thresholds) (tag : View d P → Finset (Kind d P)) (τ : Kind d P)
    (gs hs : List (List (View d P))) (Λ : Finset (GapLabel d P)) (x : Stock d),
    0 < k → Marked tag τ (gs++hs) → Uses (gapLabel B τ) Λ (gs++hs) →
    Greedy.Blocks (gapLabel B τ) Λ (k+2) hs → Recorded x (gs++hs).flatten →
    ∃ F E us es vs Ω,
      hs.flatten = (F::us)++(E::es)++vs ∧ Begins tag τ (gs++hs).flatten ∧
      τ ∈ tag F ∧ τ ∈ tag E ∧ Begins tag τ vs ∧
      Uses Visit.letter Ω (trail (gs++hs).flatten) ∧
      Complete Visit.letter Ω k (trail (F::us)) ∧ Greedy.Full Visit.letter Ω (trail (E::es)) ∧
      Repeated B τ.2.1 τ.1 x (trail gs.flatten++trail (F::us)++trail (E::es)) (trail vs)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
