import Statements.EditSelection
import Mathlib.Data.Multiset.Bind

/-! WA E.4–E.5 and CI §2. An occurrence is identified by its projected
base and edge inventory. The graph and tested sites stay fixed within
one position. The original order may differ for every copy. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

variable {d : ℕ}

structure Pattern (d : ℕ) where
  base : Config d
  letters : Multiset (Arc d)
  deriving DecidableEq

def project (S : Finset (Fin d)) (p : ℕ) (x : Row d) : Config d :=
  ⟨p,fun i => if i ∈ S then (x i).toNat else 0⟩

inductive Packed (G : List (Arc d)) (S : Finset (Fin d)) :
    ℕ → Row d → List (Arc d) → ℕ → Multiset (Pattern d) → Prop
  | skip {p x w q} (hw : Walk G p w q) (hl : Legal S x w) : Packed G S p x w q 0
  | keep {p x w} (hr : Return G S S x p w) (hn : w ≠ []) :
      Packed G S p x w p {⟨project S p x,w⟩}
  | join {p x u q v r s t} (hl : Packed G S p x u q s)
      (hr : Packed G S q (x + effect u) v r t) : Packed G S p x (u ++ v) r (s+t)

structure Action (d : ℕ) where
  pattern : Pattern d
  copiesUsed : ℕ
  replacement : List (Arc d)
  erased : List (Arc d)

def Action.Valid (G : List (Arc d)) (S : Finset (Fin d)) (a : Action d) :=
  1 ≤ a.copiesUsed ∧
    Return G S S (Raw.Terminal.marking a.pattern.base) a.pattern.base.pc a.replacement ∧
    ((a.replacement ++ a.erased : List (Arc d)) : Multiset (Arc d)) =
      a.copiesUsed • a.pattern.letters

def need (a : Action d) := Multiset.replicate a.copiesUsed a.pattern

def demand (as : List (Action d)) := (as : Multiset (Action d)).bind need

def TileEdits : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d)
    (w : List (Arc d)) (q : ℕ) (s : Multiset (Pattern d)), Packed G S p x w q s →
    s.bind Pattern.letters ≤ (w : Multiset (Arc d)) ∧
    ∀ as : List (Action d), (∀ a ∈ as, a.Valid G S) → demand as ≤ s →
      ∃ y, Walk G p y q ∧ Legal S x y ∧
        (∀ i ∈ S, effect y i = effect w i) ∧ (y ++ as.flatMap Action.erased).Perm w

end VASS.Ordinary.Travel.Pricing.Tiles
