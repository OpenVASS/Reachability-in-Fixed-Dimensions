import Statements.StoredLevels
import Proofs.Upper.Equations.Selection

/-! A bound on defining equations also gives a bound on generators.
Apply coordinate selection to the equations. A second application
checks both inclusions by symmetry of the scalar product. -/

namespace VASS.Linear.Grouping

open Ordered

variable {d M L E B : ℕ} {H : Space d} {I : Type} {A : I → Price d} {x y : Stock d}

namespace Equations

private def orthogonal (x : Stock d) : Space d where
  carrier := {y | ∑ i, y i * x i = (0 : ℝ)}
  add_mem' := by
    intro y z hy hz
    change (∑ i, y i * x i) = 0 at hy
    change (∑ i, z i * x i) = 0 at hz
    change (∑ i, (y+z) i * x i) = 0
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hy,hz,add_zero]
  zero_mem' := by
    change (∑ i, (0 : Stock d) i * x i) = 0
    simp
  smul_mem' := by
    intro a y hy
    change (∑ i, y i * x i) = 0 at hy
    change (∑ i, (a • y) i * x i) = 0
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hy,mul_zero]

private theorem column (A : I → Price d) (j : I) : liftRow (A j) ∈ generated A :=
  Submodule.subset_span ⟨j,rfl⟩

private theorem annihilate (h : Defines A H) (hx : x ∈ H) (hy : y ∈ generated A) :
    (∑ i, y i * x i) = 0 := by
  have hs : generated A ≤ orthogonal x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (h _).mp hx j
  exact hs hy

private theorem reverse {J : Type} {B : J → Price d} (h : Defines B (generated A))
    (hy : y ∈ generated B) (i : I) : evaluate (A i) y = 0 := by
  have hh := annihilate h (column A i) hy
  simpa only [evaluate,liftRow,mul_comm] using hh

theorem small_kernel (ha : Fits M A) (hd : Defines A H) :
    SmallSpace H (minorSize d M) := by
  obtain ⟨_,_,_,B,_,_,_,_,_,hb,hB,_⟩ := coordinate_selection A M ha
  obtain ⟨_,_,_,C,_,_,_,_,_,_,hC,_⟩ := coordinate_selection B _ hb
  have he : generated B = H := by
    apply le_antisymm
    · exact fun y hy => (hd y).mpr (reverse hB hy)
    intro x hx
    apply (hC x).mpr
    intro i
    have hi : liftRow (C i) ∈ generated A := (hB _).mpr (reverse hC (column C i))
    exact annihilate hd hx hi
  refine ⟨Set.range B,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hb i
  rw [← he,generated]
  have he' : liftRow '' Set.range B = Set.range fun i => liftRow (B i) := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨B i,⟨i,rfl⟩,rfl⟩
  rw [he']

end Equations
end VASS.Linear.Grouping
