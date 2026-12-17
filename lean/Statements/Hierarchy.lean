import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate

/-!
The finite fast-growing hierarchy. We use binary words (with a leading
delimiter in their numeric encoding) and deterministic register machines.
A time step is a single increment or a branch with conditional decrement.
All registers range over ℕ. The machine and the number of registers are
fixed independently of the input.
-/

namespace VASS

abbrev Word := List Bool

/-- The first bit of the word is the low bit. The delimiter distinguishes
the empty word and retains all zeros. -/
def encode : Word → ℕ
  | [] => 1
  | b :: w => 2 * encode w + b.toNat

def F : ℕ → ℕ → ℕ
  | 0 => Nat.succ
  | k + 1 => fun n => (F k)^[n + 1] n

/-- A cofinal family of time bounds for the predecessor function class. -/
def pad (k c n : ℕ) := (F (k - 1))^[c] (n + c)

/-- A unary length prefix lets a binary tape distinguish the end of
the input from more cells containing the blank bit. -/
def inputBits (w : Word) : Word := List.replicate w.length false ++ true :: w

def inputCode (w : Word) := encode (inputBits w)

inductive Instruction (ι Q : Type)
  | inc (register : ι) (next : Q)
  | branch (register : ι) (ifZero ifPositive : Q)
  | halt (answer : Bool)

structure Machine (r q : ℕ) where
  input : Fin r
  start : Fin q
  code : Fin q → Instruction (Fin r) (Fin q)

namespace Machine

variable {r q : ℕ}

abbrev Config (r q : ℕ) := Fin q × (Fin r → ℕ)

def initial (M : Machine r q) (w : Word) : Config r q :=
  (M.start, fun i => if i = M.input then inputCode w else 0)

def next (M : Machine r q) (x : Config r q) : Config r q :=
  match M.code x.1 with
  | .inc i p => (p, Function.update x.2 i (x.2 i + 1))
  | .branch i p s =>
    if x.2 i = 0 then (p, x.2) else (s, Function.update x.2 i (x.2 i - 1))
  | .halt _ => x

def answers (M : Machine r q) (w : Word) (t : ℕ) (b : Bool) : Prop :=
  M.code ((M.next^[t] (M.initial w)).1) = .halt b

end Machine

/-- Deterministic time at the finite levels used here (k ≥ 3). The
machine must halt on every input, including negative inputs. -/
def InClass (k : ℕ) (L : Word → Prop) : Prop :=
  ∃ (r q c : ℕ) (M : Machine r q), ∀ w,
    ∃ b, M.answers w (F k (pad k c w.length)) b ∧ (L w ↔ b = true)

end VASS
