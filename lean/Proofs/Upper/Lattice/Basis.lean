import Proofs.Upper.Lattice.Exact

/-! A maximum nonzero minor chooses simultaneous correcting columns,
including when their individual visits have smaller spans. -/

namespace VASS.Linear

variable {I J : Type} {h : ℕ} {A : J → I → ℤ}
    {r : Fin h → J} {c : Fin h → I}

theorem columns_minor {δ : ℕ} (ha : MinorBound A δ) : MinorBound (columns A c) δ :=
  fun n s t => ha n s (c ∘ t)

theorem columnSpace_le : columnSpace (columns A c) ≤ columnSpace A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact Submodule.subset_span ⟨c k,rfl⟩

namespace Lattice

open Minor

theorem relation (hm : ∀ m, Has A (fun _ => True) m → m ≤ h) (i : I) :
    ∃ v : Fin h → ℤ, ∀ j, ∑ k, v k * A j (c k) = (square A r c).det * A j i := by
  let z := cof A r (front i c)
  refine ⟨fun k => -z k.succ,fun j => ?_⟩
  have he : (square A (front j r) (front i c)).det = 0 := by
    by_contra hn
    exact Nat.not_succ_le_self h (hm _ ⟨_,_,fun _ => trivial,hn⟩)
  rw [← expand,Fin.sum_univ_succ,front_zero,cof_zero] at he
  simp only [front_succ] at he
  simp only [neg_mul,Finset.sum_neg_distrib]
  rw [mul_comm (square A r c).det,eq_neg_of_add_eq_zero_left he]
  exact congrArg Neg.neg (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

theorem spans (hn : (square A r c).det ≠ 0)
    (hm : ∀ m, Has A (fun _ => True) m → m ≤ h) :
    columnSpace (columns A c) = columnSpace A := by
  apply le_antisymm columnSpace_le
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change InSpace (columns A c) (fun j => A j i)
  obtain ⟨v,hv⟩ := relation (c := c) (r := r) hm i
  have hd : ((square A r c).det : ℚ) ≠ 0 := by exact_mod_cast hn
  apply inSpace_iff.mpr
  refine ⟨fun k => (v k : ℚ) / (square A r c).det,fun j => ?_⟩
  simp only [columns,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply (div_eq_iff hd).mpr
  rw [mul_comm (A j i : ℚ)]
  exact_mod_cast hv j

end Lattice

theorem select_basis : SelectBasis := by
  intro I J _ _ A
  obtain ⟨h,⟨r,c,_,hn⟩,hm⟩ := Minor.maximum A (fun _ => True)
  have hr := square_rows hn
  have hc := square_cols hn
  exact ⟨h,r,c,Int.natAbs_pos.mpr hn,hr,hc,
    by simpa using Fintype.card_le_of_injective r hr,
    by simpa using Fintype.card_le_of_injective c hc,Lattice.spans hn hm⟩

end VASS.Linear
