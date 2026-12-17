import Statements.Ordinary
import Statements.Linear

/-! Walks forget enabling. Every edge in a walk must still be listed
and every control must match. Simple cycles have distinct sources. -/

namespace VASS.Ordinary

variable {d : ℕ}

abbrev Row (d : ℕ) := Fin d → ℤ

inductive Walk (G : List (Arc d)) : ℕ → List (Arc d) → ℕ → Prop
  | nil (p) : Walk G p [] p
  | cons {a w q} : a ∈ G → Walk G a.dst w q → Walk G a.src (a::w) q

def effect (w : List (Arc d)) : Row d := fun i => (w.map (fun a => a.change i)).sum

def pairing (f v : Row d) : ℤ := ∑ i, f i * v i

def cost (f : Row d) (w : List (Arc d)) : ℤ := pairing f (effect w)

def SimpleCycle (G w : List (Arc d)) : Prop :=
  (∃ p, Walk G p w p) ∧ w ≠ [] ∧ (w.map Arc.src).Nodup

def CycleNonnegative (G : List (Arc d)) (f : Row d) : Prop :=
  ∀ w, SimpleCycle G w → 0 ≤ cost f w

/-- A word of edges has an inventory given by its multiplicities.
Permutation equality preserves that inventory even with parallel edges. -/
def CycleErasure : Prop :=
  ∀ {d : ℕ} (G w : List (Arc d)) (p q : ℕ), Walk G p w q →
    ∃ (r : List (Arc d)) (cs : List (List (Arc d))),
      Walk G p r q ∧ (r.map Arc.src ++ [q]).Nodup ∧
      (∀ c ∈ cs, SimpleCycle G c) ∧ w.Perm (r ++ cs.flatten)

def ReachControl (G : List (Arc d)) (p q : ℕ) : Prop := ∃ w, Walk G p w q

def SameComponent (G : List (Arc d)) (p q : ℕ) : Prop :=
  ReachControl G p q ∧ ReachControl G q p

end VASS.Ordinary
