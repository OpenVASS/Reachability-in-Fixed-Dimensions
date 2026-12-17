import Statements.RunScan

/-! Scan in opposite directions without crossing an earlier cut.
If the scans exhaust the walk or one of them fails, at most two
sides suffice and each nonempty one has a bounded active row. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


def Thin (G : List (Arc d)) (J : Finset (Fin d)) (x : Config d) (w : List (Arc d)) (U : ℕ) :=
  w = [] ∨ ∃ i ∈ J, Limited G x w i U

def Divided (F : Journey d) (J : Finset (Fin d)) (U : ℕ) :=
  ∃ u v z, F.word = u ++ v ∧ Run F.graph F.start u z ∧ Run F.graph z v F.finish ∧
    Thin F.graph J F.start u U ∧ Thin F.graph J z v U

structure Middle (d : ℕ) where
  before : List (Arc d)
  middle : List (Arc d)
  rest : List (Arc d)
  first : Config d
  last : Config d
  left : List (Chunk d)
  right : List (Chunk d)

structure Middle.Cut (A : Middle d) (F : Journey d) (W V : Finset (Fin d)) (s H U : ℕ) : Prop where
  split : F.word = A.before ++ A.middle ++ A.rest
  left : Sweep F.graph s H U W F.start A.before A.first A.left
  run : Run F.graph A.first A.middle A.last
  nonempty : A.middle ≠ []
  right : Sweep (back F.graph) s H U V F.finish (back A.rest) A.last A.right

def ScanPair : Prop :=
  ∀ {d : ℕ} (F : Journey d) (J W V : Finset (Fin d)) (R : ℕ → ℕ) (a b n L : ℕ),
    Run F.graph F.start F.word F.finish → BoundUpdates F.graph L → StrictMono R →
    a + Scan.width d (n+V.card+W.card) ≤ b → W ⊆ J → V ⊆ J →
    (∀ i ∈ W, F.start.stock i ≤ R a) → (∀ i ∈ V, F.finish.stock i ≤ R a) →
    let U := R b + L
    Divided F J U ∨
    ∃ l h A, WindowLeft d a b n l h ∧ Middle.Cut A F W V (R l) (R h) U ∧
      Thin F.graph J F.start A.before U ∧ Thin F.graph J A.last A.rest U

end VASS.Ordinary.Raw.Terminal
