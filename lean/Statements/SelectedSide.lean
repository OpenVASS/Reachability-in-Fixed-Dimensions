import Statements.PlacedStops
import Statements.ScannedInput

/-! Ordered stock plans permitting release circuits in peak parts.
Each part may use a different selection argument. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L U B M N E X s h D S T p q : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W V F : Finset (Fin d)} {A : Chunk d} {a : Arc d} {H : Space d}
  {t us vs : List (Site d)} {Y : Site d} {cs : List (Chunk d)}
  {Z : MovementPlan d} {m n : List (MovementPlan d)} {α : Stock d}

structure StagedSide (G : List (Arc d)) (J : Finset (Fin d)) (x y : Config d)
    (cs : List (Chunk d)) (M B N : ℕ) (m : List (MovementPlan d)) : Prop where
  parts : m.map MovementPlan.part = cs
  placed : ∀ Z ∈ m, Staged G Z.part M Z.sites
  count : (m.flatMap MovementPlan.sites).length ≤ d*B
  ready : ∀ Y ∈ m.flatMap MovementPlan.sites, Y.Ready M
  tests : MovementPlan.Tests J N (liftMark x.stock) m
  finish : ∀ i, |(x.stock i : ℝ) + billSum (m.flatMap MovementPlan.sites) i - y.stock i| ≤ N

def SelectedSide : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (J W : Finset (Fin d))
    (x y : Config d) (w : List (Arc d)) (cs : List (Chunk d)) (s h U M E : ℕ),
    Sweep G s h U W x w y cs →
    (∀ C ∈ cs, ∃ t, Selected G (J \ C.waiting) C M E t) →
    ∃ m, StagedSide G J x y cs M M (d*(U+E)) m

def MixedParts (H : Space d) (J : Finset (Fin d)) (cs : List (Chunk d)) :=
  ∀ C ∈ cs, Compressible (silentSpace H C.waiting) (J \ C.waiting) ∨ rankOn H C.waiting ≤ 2

def MixedSide : Prop :=
  ∃ a b, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J W : Finset (Fin d))
    (x y : Config d) (w : List (Arc d)) (cs : List (Chunk d)) (L s h U : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → CoversClosed G H →
    Sweep G s h U W x w y cs → MixedParts H J cs →
    let M := elementary a (L+s)
    ∃ m, StagedSide G J x y cs M M (elementary b (L+s+U)) m

end VASS.Ordinary.Raw.Terminal
