import Statements.Serialization
import Statements.Tape
import Mathlib.Data.Int.Basic

/-!
A deterministic multitape Turing transducer. The read-only input is a
binary word followed by an end marker. The output is write-only. Every
work tape is binary, initially blank, two-way infinite. One step reads
all scanned symbols and chooses one instruction from the finite table.
-/

namespace VASS

inductive Move
  | left | stay | right

def Move.shift : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

structure WorkTape where
  head : ℤ
  cell : ℤ → Bool

def WorkTape.tick (x : WorkTape) (v : Bool × Move) : WorkTape :=
  ⟨x.head + v.2.shift, Function.update x.cell x.head v.1⟩

structure TapeAction (q r : ℕ) where
  state : Fin q
  consume : Bool
  emit : Option Bool
  work : Fin r → Bool × Move

structure Transducer (q r : ℕ) where
  start : Fin q
  /-- `none` on input indicates the end. Returning `none` halts. -/
  code : Fin q → Option Bool → (Fin r → Bool) → Option (TapeAction q r)

namespace Transducer

variable {q r : ℕ}

structure Config (q r : ℕ) where
  state : Fin q
  input : Word
  output : Word
  work : Fin r → WorkTape

def initial (M : Transducer q r) (w : Word) : Config q r :=
  ⟨M.start,w,[],fun _ => ⟨0,fun _ => false⟩⟩

def action (M : Transducer q r) (x : Config q r) :=
  M.code x.state x.input.head? (fun i => (x.work i).cell (x.work i).head)

def next (M : Transducer q r) (x : Config q r) : Config q r :=
  match M.action x with
  | none => x
  | some a =>
    ⟨a.state,if a.consume then x.input.tail else x.input,
      x.output ++ a.emit.toList,fun i => (x.work i).tick (a.work i)⟩

def prints (M : Transducer q r) (w v : Word) (t : ℕ) : Prop :=
  let x := M.next^[t] (M.initial w)
  M.action x = none ∧ x.output = v

end Transducer

def ReductionTime (k : ℕ) (f : Word → Word) : Prop :=
  ∃ (q r c : ℕ) (M : Transducer q r), ∀ w, M.prints w (f w) (pad k c w.length)

def TransducerHard (k d : ℕ) : Prop :=
  ∀ L, TapeTime k L → ∃ G : Word → Graph (Fin d),
    ReductionTime k (fun w => edgeWord (G w)) ∧ ∀ w, L w ↔ ReachesZero (G w)

def TransducerLowerBound : Prop := ∀ d : ℕ, 6 ≤ d → TransducerHard (d/2) d

/-- Invalid encodings are rejected. -/
def ReachabilityLanguage (d : ℕ) (v : Word) : Prop :=
  ∃ G : Graph (Fin d), edgeWord G = v ∧ ReachesZero G

def ManyOneHard (k : ℕ) (P : Word → Prop) : Prop :=
  ∀ L, TapeTime k L → ∃ f : Word → Word, ReductionTime k f ∧ ∀ w, L w ↔ P (f w)

def ReachabilityHardness : Prop :=
  ∀ d : ℕ, 6 ≤ d → ManyOneHard (d/2) (ReachabilityLanguage d)

end VASS
