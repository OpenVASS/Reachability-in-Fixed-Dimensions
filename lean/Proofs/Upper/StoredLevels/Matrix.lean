import Proofs.Upper.StoredLevels.Dual
import Proofs.Upper.OuterPorts.Active
import Proofs.Upper.Eliminate.Restore

/-! Append the fixed zero-coordinate equations to a bounded defining
matrix. The old levels and the stored coordinate bounds control all
new right hand sides at once. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}

namespace StoredLevels

variable {R : Fin d → Price d} {ξ : Stocking d}

def matrix (R : Fin d → Price d) (D : Finset (Fin d)) :
    Fin d ⊕ Fin d → Price d :=
  Sum.elim R (fun i => if i ∈ D then Eliminate.unit i else 0)

theorem fits (hR : Fits M R) (hm : 1 ≤ M) : Fits M (matrix R D) := by
  intro j i
  cases j with
  | inl j => exact hR j i
  | inr j =>
    simp only [matrix,Sum.elim_inr]
    by_cases h : j ∈ D
    · simp only [if_pos h,Eliminate.unit]
      split_ifs <;> simp [hm]
    simp [h]

theorem defines (hd : Defines R H) : Defines (matrix R D) (silentSpace H D) := by
  intro v
  constructor
  · intro hv j
    cases j with
    | inl j => exact (hd v).mp hv.1 j
    | inr j =>
      by_cases h : j ∈ D
      · simpa [matrix,h,Outer.unit_value] using hv.2 j h
      simp [matrix,h,evaluate]
  intro h
  refine ⟨(hd v).mpr (fun j => h (.inl j)),?_⟩
  intro i hi
  simpa [matrix,hi,Outer.unit_value] using h (.inr i)

theorem readings (hR : Fits M R) (hd : Defines R H)
    (hx : Level H B ξ) (hv : ∀ i ∈ D, ξ i ≤ U) :
    SmallReadings (d*M*B+U) (matrix R D) ξ := by
  intro j
  cases j with
  | inl j => exact (level_readings hd hR hx j).trans (Nat.le_add_right ..)
  | inr i =>
    by_cases h : i ∈ D
    · simpa [matrix,h] using (hv i h).trans (Nat.le_add_left U (d*M*B))
    simp [matrix,h,Linear.read]

def offset (d L E B : ℕ) :=
  (d * minorSize d L * E + B) * coefficientFactor d (d+d) (minorSize d L)

theorem simultaneous (hs : SmallSpace H L) (D : Finset (Fin d)) :
    SmallSpace (silentSpace H D) (minorSize d (minorSize d L)) ∧
    ∀ (ξ : Stocking d) (E B : ℕ), Level H E ξ → (∀ i ∈ D, ξ i ≤ B) →
      Level (silentSpace H D) (offset d L E B) ξ := by
  obtain ⟨R,hR,hd⟩ := small_equations H L hs
  have hm := minor_pos d L
  have hj := fits (D := D) hR hm
  have he := defines (D := D) hd
  refine ⟨Grouping.Equations.small_kernel hj he,?_⟩
  intro ξ E B hx hv
  obtain ⟨u,_,hu,hb⟩ := linear_rhs hj hm (readings hR hd hx hv)
  rw [Fintype.card_sum,Fintype.card_fin] at hb
  refine ⟨liftMark u,?_,(he _).mpr ?_⟩
  · intro i
    have h : u i ≤ offset d L E B := hb i
    simp only [liftMark,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (u i))]
    exact_mod_cast h
  intro j
  rw [evaluate_sub,price_mark,price_mark,hu,sub_self]

end StoredLevels
end VASS.Ordinary.Raw.Terminal
