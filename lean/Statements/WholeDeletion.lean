import Statements.Holding

/-! WA D.2–D.3. Apply shortening simultaneously to the executable
returns, the counts of groups and private slack variables for the
weak tests. The conclusion counts deleted edges in the original graphs. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d : ℕ} {K I J : Type} [Fintype K]

def lengthSum (w : K → List (Arc d)) := ∑ a, (w a).length

def observe (A : K → I → Arc d → ℤ) (w : K → List (Arc d)) (i : I) :=
  ∑ a, reading (A a i) (w a)

def words (e : K → Holding d) := fun a => (e a).inventory

def peaks (e : K → Holding d) := peakCharge fun a => (e a).peak

structure Deletion (Q : K → Query d J) (A : K → I → Arc d → ℤ)
    (C : ℕ) (e y : K → Holding d) (f : K → List (Arc d)) : Prop where
  revise : ∀ a, Holding.Revision (Q a) C (e a) (y a) (f a)
  positive : 1 ≤ lengthSum f
  bound : lengthSum f ≤ C
  zero : observe A f = 0

def WholeDeletion : Prop :=
  ∀ {d : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (Q : K → Query d J) (A : K → I → Arc d → ℤ) (e : K → Holding d)
    (k l L B C H : ℕ), 1 ≤ L →
    Fintype.card I + Fintype.card K * Fintype.card J ≤ l → Fintype.card K ≤ l →
    Shortening d k l ((B+1)*L) C H →
    (∀ a, (Q a).Ready L) → (∀ a, (Q a).guard.card ≤ k) →
    (∀ a, Limited (Q a).graph (A a) L) →
    (∀ a, (e a).sound (Q a) B) → (∀ a, (e a).high (Q a) H) →
    ((B+1)*C) * (normI (observe A (words e)) + peaks e) < lengthSum (words e) →
    ∃ y f, Deletion Q A ((B+1)*C) e y f

end VASS.Ordinary.Travel.Pricing.Shorten
