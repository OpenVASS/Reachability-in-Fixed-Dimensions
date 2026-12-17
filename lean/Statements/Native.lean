import Statements.UniformGain
import Statements.Components
import Statements.Eliminate

/-! For each strongly connected component of a chain, describe the
closed words of update vectors by a small native graph and two-sided
storage constraints. Inter-component bridges need no native copy. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def changes (w : List (Arc d)) := w.map Arc.change

def Inside (F : Finset (Fin d)) (x y : Row d) (w : List (Arc d)) :=
  Restores F w ∧ ∀ u v, w = u ++ v → ∀ i ∈ F, 0 ≤ x i + effect u i ∧ effect u i ≤ y i

structure Mirrors (G : List (Arc d)) (p : ℕ) (H : List (Arc d)) (q : ℕ)
    (F : Finset (Fin d)) (x y : Row d) : Prop where
  project : ∀ w, Walk G p w p → ∃ v, Walk H q v q ∧ Inside F x y v ∧ changes v = changes w
  lift : ∀ v, Walk H q v q → Inside F x y v → ∃ w, Walk G p w p ∧ changes w = changes v

def Native (G : List (Arc d)) (L V : ℕ) :=
  ∀ p, ∃ (H : List (Arc d)) (F : Finset (Fin d)),
    H.length ≤ L ∧ BoundUpdates H V ∧
    ∀ q, SameComponent G p q → ∃ r x y, Mirrors G q H r F x y

/-- A chain may have many copies and arbitrary bridge updates.
Only the internal arcs of each component enter these two bounds. -/
def LocalGraphs (G : List (Arc d)) (L V : ℕ) :=
  ∀ p, ∃ H : List (Arc d), H ⊆ G ∧ H.length ≤ L ∧ BoundUpdates H V ∧
    ∀ a ∈ G, SameComponent G p a.src → SameComponent G p a.dst → a ∈ H

def NativeChain : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (L V : ℕ), LocalGraphs G L V → Native G L V

def NativeGraphs : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (L V : ℕ), G.length ≤ L → BoundUpdates G V → Native G L V

def NativeStore : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (L V B : ℕ) (i : Fin d),
    Native G L V → Native (Store.product G (Eliminate.unit i) B) L V

def NativeSlots : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (L V : ℕ) (J : Journey d),
    Native G L V → Slot G J → Native J.graph L V

def Supply (G : List (Arc d)) (p : ℕ) (C U : Finset (Fin d)) (cs : List (List (Arc d))) :=
  (∀ w ∈ cs, Restores C w ∧ ∃ q, SameComponent G p q ∧ Walk G q w q) ∧
  ∀ i ∈ U, 0 < effect cs.flatten i

def nativeSize (d L V : ℕ) := gainSize (d+d) L V

def ProductGain : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p L V : ℕ) (C U : Finset (Fin d)),
    Native G L V → (∃ cs, Supply G p C U cs) →
    ∃ cs, Supply G p C U cs ∧ cs.flatten.length + cs.length ≤ nativeSize d L V

end VASS.Ordinary.Travel
