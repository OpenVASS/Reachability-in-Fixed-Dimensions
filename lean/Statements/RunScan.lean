import Statements.FrameStore
import Statements.Band

/-! Scan actual runs using a finite portion of one increasing
sequence of scales. The unused band of indices pays for the
remaining scans. At a cut every surviving coordinate was small
throughout the part, including at every earlier peak. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


structure Chunk (d : ℕ) where
  start : Config d
  finish : Config d
  word : List (Arc d)
  waiting : Finset (Fin d)
  after : Finset (Fin d)

def Chunk.opened (A : Chunk d) := A.waiting \ A.after

structure Chunk.Good (A : Chunk d) (G : List (Arc d)) (s H U : ℕ) : Prop where
  run : Run G A.start A.word A.finish
  nonempty : A.word ≠ []
  progress : A.after ⊂ A.waiting
  entry : ∀ i ∈ A.waiting, A.start.stock i ≤ s
  hits : ∀ i ∈ A.opened, Reaches (fun j => A.start.stock j) A.word i H
  ceiling : ∀ i ∈ A.waiting, Limited G A.start A.word i U
  small : ∀ i ∈ A.after, Limited G A.start A.word i s

inductive Sweep (G : List (Arc d)) (s H U : ℕ) :
    Finset (Fin d) → Config d → List (Arc d) → Config d → List (Chunk d) → Prop
  | nil (x) : Sweep G s H U ∅ x [] x []
  | cons {A : Chunk d} {y w t} :
      A.Good G s H U → Sweep G s H U A.after A.finish w y t →
      Sweep G s H U A.waiting A.start (A.word ++ w) y (A::t)

def WindowLeft (d a b n l h : ℕ) := a ≤ l ∧ h ≤ b ∧ l + Scan.width d n ≤ h

def ScanSide : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (w : List (Arc d))
    (W : Finset (Fin d)) (R : ℕ → ℕ) (a b n L : ℕ),
    Run G x w y → BoundUpdates G L → StrictMono R →
    a + Scan.width d (n + W.card) ≤ b → (∀ i ∈ W, x.stock i ≤ R a) →
    let U := R b + L
    (∃ i ∈ W, Limited G x w i U) ∨
    ∃ l h u v z t, WindowLeft d a b n l h ∧ w = u ++ v ∧
      Sweep G (R l) (R h) U W x u z t ∧ Run G z v y

end VASS.Ordinary.Raw.Terminal
