import Mathlib.Data.Nat.Notation

/-!
The rank accounting of Sections 2–4 of the even-dimensional argument.
The two rules differ in the rank-one shortcut and the critical sum.
The positive rule applies only when the fixed ambient stock space has
a direction strictly positive on the original tests.
-/

namespace VASS.Rank

inductive Rule
  | ordinary
  | positive
  deriving DecidableEq

def Rule.shift : Rule → ℕ
  | .ordinary => 0
  | .positive => 1

/-- Charge for stock rank q. An injective start counts as reserved. -/
def charge (q : ℕ) (reserved : Bool) :=
  if q ≤ 1 ∨ reserved then q else q + 1

def slot (u : ℕ) := max 1 (u/2)

/-- p is the projected graph rank, f is the charge. -/
def selection (r : Rule) (p f : ℕ) :=
  if p = 0 ∨ f ≤ r.shift then 1 else max 2 (min p ((p+f-r.shift)/2))

/-- To stay at the current level after a single lost projected rank,
the entering record must have the upper critical sum. -/
def Critical : Prop :=
  ∀ r j p f p' f', 3 ≤ j → selection r p f ≤ j → p' < p → f' ≤ f →
    j ≤ selection r p' f' →
    j < p ∧ p+f = 2*j + 1 + r.shift ∧ p' + 1 = p ∧ f' = f

/-- A failed second store, or losing a charge after the first, descends. -/
def TwoLosses : Prop :=
  ∀ r j p f p' f', 3 ≤ j → selection r p f ≤ j → p' < p → f' ≤ f →
    p'+f'+2 ≤ p+f → selection r p' f' < j

/-- The two different cases of level two above projected rank three. -/
def Exceptional : Prop :=
  ∀ r p q reserved, 3 < p → selection r p (charge q reserved) = 2 →
    p = 4 ∧ ((r = .ordinary ∧ q = 1) ∨ (r = .positive ∧ q = 2 ∧ reserved = true))

/-- The new peak parts placed in the lower induction of the top step.
At R-1 with known level and at R-2 with unknown level, either a split
or a store must first reduce the sum by one. -/
def TopLevels : Prop :=
  ∀ i p f : ℕ, 4 ≤ i →
    (p+f ≤ 2*i-2 → selection .positive p f ≤ i-2) ∧
    (p+f ≤ 2*i-3 → selection .ordinary p f ≤ i-2) ∧
    (p ≤ 2*i-3 → slot p ≤ i-2)

end VASS.Rank
