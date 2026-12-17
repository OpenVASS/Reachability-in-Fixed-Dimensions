import Statements.Upper
import Statements.Hardness

/-!
A deterministic exhaustive search and its work convention. Charge for
the fully expanded cutoff, and for reading the graph and comparing,
applying or rejecting transitions at every visited prefix. The local
charge allows polynomial work even on unary counter values.
-/

namespace VASS.Ordinary

variable {d : ℕ}

/-- A negative result in any coordinate disables the entire arc. -/
def Arc.fire (a : Arc d) (x : Config d) : Option (Config d) :=
  if x.pc = a.src ∧ ∀ i, 0 ≤ (x.stock i : ℤ) + a.change i then
    some ⟨a.dst,fun i => ((x.stock i : ℤ) + a.change i).toNat⟩
  else none

structure Answer where
  yes : Bool
  work : ℕ

def Instance.localWork (A : Instance d) (x : Config d) : ℕ :=
  (A.graph.length + 1) * (2^A.size + x.pc + (∑ i, x.stock i) + 2)^4

def Instance.search (A : Instance d) : ℕ → Config d → Answer
  | 0, x => ⟨decide (x = A.target), A.localWork x⟩
  | n+1, x =>
    let children := A.graph.map fun a =>
      match a.fire x with
      | none => Answer.mk false 0
      | some y => A.search n y
    ⟨decide (x = A.target) || children.any Answer.yes,
      A.localWork x + (children.map Answer.work).sum⟩

def paddingWork (c s : ℕ) : ℕ :=
  s + c + 1 + Numerical.sum (fun i => Numerical.expansion 2 ((F 2)^[i] (s+c))) c

def Instance.decideWith (A : Instance d) (k c : ℕ) : Answer :=
  let a := A.search (cutoff k c A.size) A.source
  ⟨a.yes, a.work + paddingWork c A.size + Numerical.expansion k (elementary c A.size)⟩

/-- The program, including cutoff evaluation, is fixed across dimensions. -/
def SearchBound (P : ∀ d, Instance d → Prop) (level : ℕ → ℕ) : Prop :=
  ∃ c b, ∀ (d : ℕ) (A : Instance d), P d A →
    let r := A.decideWith (level d) c
    (r.yes = true ↔ Reachable A) ∧ r.work ≤ cutoff (level d) b A.size

end VASS.Ordinary
