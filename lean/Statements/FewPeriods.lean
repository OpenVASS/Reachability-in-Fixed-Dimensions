import Statements.Periods

/-! A polynomial bound in the number of bits suffices for the
number of different batch sums in the planar schedule. -/

namespace VASS.Ordinary.Raw.Plane

def supportBound (d N : ℕ) := ((N+2)*d+N+2)*d

def FewPeriods : Prop :=
  ∀ {d : ℕ} (s : Finset (Row d)) (n : Row d → ℕ) (N : ℕ),
    (∀ v ∈ s, ∀ i, (v i).natAbs ≤ 2^N) →
    ∃ t : Finset (Row d), t ⊆ s ∧ t.card ≤ supportBound d N ∧
      ∃ m : Row d → ℕ, ∀ i, ∑ v ∈ t, (m v : ℤ)*v i = ∑ v ∈ s, (n v : ℤ)*v i

end VASS.Ordinary.Raw.Plane
