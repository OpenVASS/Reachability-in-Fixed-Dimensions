import Proofs.Upper.FLPhysical.Base
import Proofs.Upper.FLTransfer.Extension
import Proofs.Upper.FLTransfer.Affine

/-! FL Theorem 1. Choose the recovery rows independently of the
entering stock, and use the old prefixes to center the affine readings. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer.RankSelection

variable {d n P D A : ℕ} {V : Space d} {T R : Finset (Fin d)}
    {S : Positions d n P} {x : Stock d}

theorem extension_matrix (hs : SmallKernel V D) (hr : R ⊆ T)
    (he : rankOn V R = rankOn V T) :
    ∃ a : Fin d → Stock d, (∀ j ∈ T, ∀ i ∈ R, |a j i| ≤ (Shift.cost d D 1 : ℝ)) ∧
      ∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i := by
  have rows (j : Fin d) : ∃ r : Stock d, j ∈ T →
      (∀ i, |r i| ≤ (Shift.cost d D 1 : ℝ)) ∧
      (∀ v ∈ V, v j = ∑ i ∈ R, r i * v i) := by
    by_cases hj : j ∈ T
    · obtain ⟨r,h⟩ := extension_row hs hr he hj
      exact ⟨r, fun _ => h⟩
    exact ⟨0, fun h => (hj h).elim⟩
  choose a ha using rows
  exact ⟨a, fun j hj i _ => (ha j hj).1 i, fun v hv j hj => (ha j hj).2 v hv⟩

theorem physical_geometry (hs : SmallKernel V D) (hr : R ⊆ T)
    (he : rankOn V R = rankOn V T) (hv : S.Valid)
    (ho : ∀ t v, S.offers t v → v ∈ V) (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (hA : Shift.cost d D 1 ≤ A) :
    ∃ (a : Fin d → Stock d) (b : Stock d),
      (∀ v ∈ V, ∀ j ∈ T, v j = ∑ i ∈ R, a j i * v i) ∧
      ∀ k j, j ∈ T \ R →
        |(x + ((List.ofFn S.old).take k).sum) j - b j| ≤ (A:ℝ)*reading R x S.old k := by
  obtain ⟨a, hbound, ha⟩ := extension_matrix hs hr he
  have hmove (j : Fin d) (hj : j ∈ T) (t : ℕ) :
      physicalStock S x t j - physicalStock S x 0 j =
        ∑ i ∈ R, a j i * (physicalStock S x t i - physicalStock S x 0 i) := by
    have hm : ((List.ofFn S.old).take t).sum ∈ V := by
      rw [Outer.prefix_sum]
      apply V.sum_mem
      intro k _
      split
      · exact ho k _ (hv.source k)
      exact V.zero_mem
    simpa [physicalStock] using ha _ hm j hj
  obtain ⟨b,hb⟩ := affine_center (Nat.cast_nonneg A)
    (fun j hj i hi => (hbound j hj i hi).trans (Nat.cast_le.mpr hA))
    (fun t _ hi => physicalStock_nonneg hp t (hr hi)) hmove
  exact ⟨a,b,ha,fun k j hj => hb k j (Finset.mem_sdiff.mp hj).1⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL
