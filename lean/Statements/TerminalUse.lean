import Statements.TerminalAnswer

/-! Reading one simultaneous answer on any of the ordinary and
return-list parts of the terminal problem. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Travel

variable {X J : Type} [Fintype X] {d : ℕ}

structure Includes (L : J → X → ℤ) (x : X → ℕ) (A : Model d) (f : A.X → X) : Prop where
  old : ∀ j, x (f j) = A.old j
  rows : ∀ i, ∃ j, ∀ v, read (L j) v = read (A.row i) (v ∘ f)

def Returned {n : ℕ} (Y : Site d) (P : Pool d n) (z : Row d)
    (h : X → ℕ) (f : Fin n → X) (T D S Q : ℕ) :=
  ∃ w, Playback Y.graph Y.guard Y.pc z (P.move (h ∘ f) D) T D Q Q (T*S^139) w

def Uses {I J H X : Type} {U : I → Type} [Fintype X] {s c : I → ℕ}
    (F : Family I X J H U d s c) (x u h : X → ℕ) (R S T Q : ℕ) :=
  (∀ (A : Model d) (f : A.X → X) (J : Journey d) (P N : ℕ), A.Ports J P R N →
    Includes F.L x A f →
    let v := combine T u h ∘ f
    Connects J (A.input v) (A.output v) N) ∧
  (∀ {n : ℕ} (Y : Site d) (P : Pool d n) (z : Row d) (B D : ℕ), D ≤ S →
    Ticket Y P z B S T Q → ∀ f : Fin n → X, Function.Injective f →
      Returned Y P z h f T D S Q)

def TerminalUse : Prop :=
  ∀ {I J H X : Type} {U : I → Type} [Fintype X] {d : ℕ} {s c : I → ℕ}
    (F : Family I X J H U d s c) (x u h : X → ℕ) (N R S T Q : ℕ),
    Answer F x u h N R S T Q → Uses F x u h R S T Q

end VASS.Ordinary.Raw.Terminal
