import Statements.Band

/-! The sign direction for a peak part at a prescribed level.
External marks live at the given exterior port. The other available
sites are exactly the previously activated sites of the group. -/

namespace VASS.Scan

open Linear

def ActivatedDirections : Prop :=
  ∀ {I J P C : Type} [Fintype I] [Fintype J] [Fintype P] (R : ℕ → ℕ)
    (W : P → Finset I) (valid : P → Mark I → Prop)
    (s : Band P I) (p : P) (marks : Set I) (port : Mark I)
    (A : J → I → ℤ) (r : C → I → ℤ) (q : C → ℕ),
    Safe R W valid s → StrictMono R →
    (∀ l, threshold (Fintype.card I) (Fintype.card J) (R l) < R (l+1)) →
    Fits (R s.low) A → (∀ c i, (r c i).natAbs ≤ R s.low) → (∀ c, 0 < q c) →
    (∀ x, valid p x → ∃ c, OnLevel A (r c) (q c) x) →
    valid p port → (∀ j ∈ W p, port j ≤ R s.low) →
    let B := threshold (Fintype.card I) (Fintype.card J) (R s.low)
    (∃ i ∈ marks, port i ≤ B) ∨
    ∃ v, Kernel A v ∧ (∀ i ∈ s.pending p, v i = 0) ∧
      (∀ i, i ∈ marks ∨ (i ∈ W p ∧ i ∉ s.pending p) → 0 < v i) ∧
      Bounded (Fintype.card I * B) v

end VASS.Scan
