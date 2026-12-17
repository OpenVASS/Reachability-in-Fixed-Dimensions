import Statements.Buffered
import Statements.Blocks
import Statements.MultiStore

/-! TQ Appendix A.1. A small lift of a return, with access in both
directions. All bounds are independent of the original length.
An arbitrary subset of guards can be ignored. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def relabel (f : ℕ → ℕ) (a : Arc d) : Arc d := ⟨f a.src,f a.dst,a.change⟩

def Reaches (x : Row d) (w : List (Arc d)) (i : Fin d) (T : ℕ) :=
  ∃ u v, w = u ++ v ∧ (T : ℤ) ≤ x i + effect u i

def Below (F : Finset (Fin d)) (x : Row d) (w : List (Arc d)) (T : ℕ) :=
  ∀ u v, w = u ++ v → ∀ i ∈ F, x i + effect u i ≤ T

def shortSize (d L V A : ℕ) := (2*L+V+A+3)^((d+3)^(d+1)+1)

def storedSize (d L T : ℕ) := L * Store.width T ^ d

def ladder (d L V M : ℕ) : ℕ → ℕ
  | 0 => M
  | k+1 =>
    let T := ladder d L V M k
    T + shortSize d (storedSize d L T) V (M+1) + 1

def liftSize (d L V M : ℕ) := storedSize d L (ladder d L V M d)

def endSize (d L V M : ℕ) := shortSize d (liftSize d L V M) V (M+1)

structure Lift (d : ℕ) where
  graph : List (Arc d)
  base : ℕ
  control : ℕ → ℕ
  word : List (Arc d)
  live : Finset (Fin d)

structure Tracks (D : Lift d) (G : List (Arc d)) (p : ℕ) (w : List (Arc d))
    (S : Finset (Fin d)) (x : Row d) : Prop where
  live : D.live ⊆ S
  projects : ∀ a ∈ D.graph, relabel D.control a ∈ G
  root : D.control D.base = p
  word : D.word.map (relabel D.control) = w
  trace : Walk D.graph D.base D.word D.base
  support : D.graph ⊆ D.word
  rooted : Rooted D.graph D.base
  guard : ∀ v, Walk D.graph D.base v D.base →
    Legal (S \ D.live) x v ∧ Restores (S \ D.live) v

def Ends (D : Lift d) (x : Row d) (B : ℕ) :=
  ∃ P Q, Walk D.graph D.base P D.base ∧ Walk D.graph D.base Q D.base ∧
    P.length ≤ B ∧ Q.length ≤ B ∧ Legal D.live x P ∧ Legal D.live x (back Q) ∧
    ∀ i ∈ D.live, 1 ≤ effect P i ∧ effect Q i ≤ -1

def LiftAccess : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p : ℕ) (w : List (Arc d)) (S : Finset (Fin d))
    (x : Row d) (L V M : ℕ), G.length ≤ L → BoundUpdates G V →
    Walk G p w p → Legal S x w → Restores S w → (∀ i ∈ S, x i ≤ M) →
    ∃ D : Lift d, Tracks D G p w S x ∧ D.graph.length ≤ liftSize d L V M ∧
      BoundUpdates D.graph V ∧ Ends D x (endSize d L V M)

end VASS.Ordinary.Travel
