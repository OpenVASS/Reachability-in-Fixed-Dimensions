import Statements.RealDual

/-! The ordered constraint lemma in WA E.3. The two readings at each
record are sufficient for the two incident cuts. A local relation
may recover any further intermediate readings existentially. -/

namespace VASS.Linear

open Finset

structure Records (V : Type) (l : ℕ) where
  active : ℕ → Finset V
  interval : ∀ ⦃t r u i⦄, t ≤ r → r ≤ u → i ∈ active t → i ∈ active u → i ∈ active r
  accept : ℕ → (V → Fin (l+1)) → (V → Fin (l+1)) → Prop
  localize : ∀ ⦃t x y x' y'⦄, accept t x y →
    (∀ i ∈ active t, x i = x' i) → (∀ i ∈ active t, y i = y' i) → accept t x' y'

def Records.Feasible {V : Type} {l : ℕ} (X : Records V l) (s : Finset ℕ) :=
  ∃ f : ℕ → V → Fin (l+1), Antitone f ∧ ∀ t ∈ s, X.accept t (f (2*t)) (f (2*t+1))

def Records.size (l a w : ℕ) := (1+(l+1)^(2*(a*w)))^(w+1)

def OrderedRecords : Prop :=
  ∀ {V : Type} {l a w : ℕ} (X : Records V l) (s : Finset ℕ) (m : ℕ → ℝ),
    0 < a → (∀ t ∈ s, 0 ≤ m t) → (∀ t ∈ s, (X.active t).card ≤ w) →
    (∀ z ⊆ s, z.card ≤ Records.size l a w → X.Feasible z) →
    ∃ g ⊆ s, X.Feasible g ∧ a * (∑ t ∈ s \ g, m t) ≤ (w : ℝ) * ∑ t ∈ s, m t

end VASS.Linear
