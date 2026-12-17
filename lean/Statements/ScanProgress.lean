import Statements.RankSchedule
import Statements.Band

/-! The three top ranks in HD §4. Only intervals still being processed
at those ranks enter the count. Lower slots go to the joint lower call. -/

namespace VASS.Budget

inductive Tier
  | original
  | framed
  | last
  deriving DecidableEq

structure Pending (d : ℕ) where
  tier : Tier
  marks : Bool → Finset (Fin d)

namespace Pending

variable {d : ℕ}

/-- The allowance for one visit, including its final replacement. -/
def unitCost (d : ℕ) := 2*d+1

def reserve (d B : ℕ) : Tier → ℕ
  | .original => (B+1)*unitCost d
  | .framed => B*unitCost d
  | .last => 0

def amount (B : ℕ) (p : Pending d) :=
  reserve d B p.tier + (p.marks false).card + (p.marks true).card + 1

def total (B : ℕ) (l : List (Pending d)) := (l.map (amount B)).sum

def children (B : ℕ) (tier : Tier) (l : List (Pending d)) : Prop :=
  match tier with
  | .original => l.length ≤ 1 ∧ ∀ p ∈ l, p.tier ≠ .original
  | .framed => l.length ≤ B ∧ ∀ p ∈ l, p.tier = .last
  | .last => l = []

def revoke (p : Pending d) (b : Bool) (j : Fin d) : Pending d :=
  ⟨p.tier,fun a => if a = b then (p.marks a).erase j else p.marks a⟩

/-- The list can change in the middle. The rest of the route keeps its
order. A single dropped mark need not remove its interval. -/
inductive Change (B : ℕ) : List (Pending d) → List (Pending d) → Prop
  | replace (u v : List (Pending d)) (p : Pending d) (l : List (Pending d)) :
      children B p.tier l → Change B (u ++ p::v) (u ++ l ++ v)
  | withdraw (u v : List (Pending d)) (p : Pending d) (b : Bool) (j : Fin d) :
      j ∈ p.marks b → Change B (u ++ p::v) (u ++ p.revoke b j :: v)

end Pending

/-- The two sets of marks may be renewed after a higher change. -/
structure ScanState (d : ℕ) (P I : Type) where
  active : List (Pending d)
  window : Scan.Band P (Fin d)
  inner : Finset I

namespace ScanState

variable {d B : ℕ} {P I : Type}

def counter (B : ℕ) (u : ScanState d P I) : Counter :=
  ⟨Pending.total B u.active, u.window.high-u.window.low, u.inner.card⟩

inductive Advance [Fintype P] (B : ℕ) (u v : ScanState d P I) : Prop
  | outer : Pending.Change B u.active v.active → Advance B u v
  | hit (R : ℕ → ℕ) (p : P) (z : List (Scan.Mark (Fin d))) :
      v.active = u.active → Scan.Refines R u.window v.window p z → Advance B u v
  | scale : v.active = u.active → u.window.low < v.window.low →
      v.window.low ≤ v.window.high → v.window.high ≤ u.window.high → Advance B u v
  | inner : v.active = u.active → v.window = u.window → v.inner ⊂ u.inner → Advance B u v

def opening (d B n : ℕ) := n*((B+2)*Pending.unitCost d)

def size (d B n p m : ℕ) :=
  1 + max (opening d B n) (max (Scan.width d (p*d+4)) m)

end ScanState

end VASS.Budget
