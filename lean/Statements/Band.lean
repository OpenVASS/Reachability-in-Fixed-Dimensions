import Statements.Levels
import Mathlib.Logic.Relation

/-!
One common band of scales for all chains and both orientations
(Section 6.3 of the five-eighths manuscript). Each group p is one
chain and orientation. A segment consists of the actual earlier
markings. Different groups need not be scanned in a fixed order.
-/

namespace VASS.Scan

variable {P I : Type}

abbrev Mark (I : Type) := I → ℕ

structure Band (P I : Type) where
  low : ℕ
  high : ℕ
  pending : P → Finset I

def width (d n : ℕ) := (4*d+8)^n

variable [Fintype I] [Fintype P]

def Band.count (s : Band P I) := ∑ p, (s.pending p).card

def initial (W : P → Finset I) : Band P I :=
  ⟨0,width (Fintype.card I) ((∑ p, (W p).card)+4),W⟩

def Safe (R : ℕ → ℕ) (W : P → Finset I) (valid : P → Mark I → Prop)
    (s : Band P I) : Prop :=
  s.low + width (Fintype.card I) s.count ≤ s.high ∧
  s.high ≤ (initial W).high ∧
  (∀ p, s.pending p ⊆ W p) ∧
  ∀ p, ∀ i ∈ W p, i ∉ s.pending p →
    ∃ x, valid p x ∧ R s.high ≤ x i ∧ ∀ j ∈ s.pending p, x j ≤ R s.low

def Hit (R : ℕ → ℕ) (s : Band P I) (p : P) (z : List (Mark I)) : Prop :=
  ∃ i ∈ s.pending p, ∃ x ∈ z, R s.high ≤ x i

/-- A successful choice preserves a spare scale for recording the cut.
Every surviving site is small throughout the segment. Every deleted site
has an actual hit on it. -/
def Refines (R : ℕ → ℕ) (s t : Band P I) (p : P) (z : List (Mark I)) : Prop :=
  s.low < t.low ∧ t.high ≤ s.high ∧
  t.low + width (Fintype.card I) t.count ≤ t.high ∧
  (∀ q, q ≠ p → t.pending q = s.pending q) ∧
  t.pending p ⊂ s.pending p ∧
  (∀ i ∈ t.pending p, ∀ x ∈ z, x i ≤ R (t.low-1)) ∧
  (∀ i ∈ s.pending p, i ∉ t.pending p → ∃ x ∈ z, R t.high ≤ x i)

abbrev Offers (P I : Type) := Band P I → P → List (Mark I) → Prop

def Eligible (R : ℕ → ℕ) (valid : P → Mark I → Prop) (O : Offers P I)
    (s : Band P I) (p : P) (z : List (Mark I)) : Prop :=
  O s p z ∧ (∀ x ∈ z, valid p x) ∧ Hit R s p z

def Next (R : ℕ → ℕ) (valid : P → Mark I → Prop) (O : Offers P I)
    (s t : Band P I) : Prop :=
  ∃ p z, Eligible R valid O s p z ∧ Refines R s t p z

/-- For any adaptive choice of admissible segments, the finite scan
can refine until there is no admissible hit. The high side witnesses
are still actual individual markings at the end. -/
def ScanBound : Prop :=
  ∀ {P I : Type} [Fintype P] [Fintype I] (R : ℕ → ℕ) (W : P → Finset I)
    (valid : P → Mark I → Prop) (O : Offers P I), StrictMono R →
    ∃ t, Relation.ReflTransGen (Next R valid O) (initial W) t ∧
      Safe R W valid t ∧ ∀ p z, ¬ Eligible R valid O t p z

end VASS.Scan
