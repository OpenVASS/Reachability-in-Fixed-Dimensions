import Proofs.Upper.LineBound.Collision

namespace VASS.Ordinary.Raw.Plane

variable {d M N D : ℕ} {s t u a b : Finset (Row d)} {n : Row d → ℕ} {v : Row d}

theorem mass (ha : a ⊆ s) (i : Fin d) (m : ℕ) :
    ∑ v ∈ s, (if v ∈ a then (m : ℤ) else 0) * v i = (m : ℤ) * combined a i := by
  simp only [combined,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr ha,Finset.mul_sum]

theorem replace (ha : a ⊆ s) (hb : b ⊆ s) (h : (a \ b).Nonempty) (he : combined a = combined b)
    (n : Row d → ℕ) :
    ∃ v ∈ s, ∃ k : Row d → ℕ, k v = 0 ∧
      ∀ i, ∑ z ∈ s, (k z : ℤ)*z i = ∑ z ∈ s, (n z : ℤ)*z i := by
  classical
  obtain ⟨v,hv,hm⟩ := Finset.exists_min_image (a \ b) n h
  obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hv
  let k : Row d → ℕ := fun z =>
    n z + (if z ∈ b then n v else 0) - (if z ∈ a then n v else 0)
  refine ⟨v,ha hx,k,by simp [k,hx,hy],?_⟩
  have h₀ (z : Row d) : (k z : ℤ) + (if z ∈ a then (n v : ℤ) else 0) =
      (n z : ℤ) + (if z ∈ b then (n v : ℤ) else 0) := by
    unfold k
    by_cases h₁ : z ∈ a
    · by_cases h₂ : z ∈ b
      · simp only [if_pos h₁,if_pos h₂];omega
      have := hm z (Finset.mem_sdiff.mpr ⟨h₁,h₂⟩)
      simp only [if_pos h₁,if_neg h₂];omega
    simp [h₁]
  intro i
  suffices h₁ : (∑ z ∈ s, (k z : ℤ)*z i) + (n v : ℤ) * combined a i =
      (∑ z ∈ s, (n z : ℤ)*z i) + (n v : ℤ) * combined a i from add_right_cancel h₁
  conv_rhs => rw [he,← mass hb]
  rw [← mass ha,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [← add_mul,← add_mul,h₀]

theorem few_periods : FewPeriods := by
  classical
  intro d s n N h
  induction s using Finset.strongInductionOn generalizing n with
  | _ s ih =>
    by_cases hs : s.card ≤ supportBound d N
    · exact ⟨s,Finset.Subset.refl _,hs,n,fun i => rfl⟩
    obtain ⟨a,b,ha,hb,hne,he⟩ := collision h (by omega)
    obtain ⟨v,hv,k,hk,hk'⟩ := replace ha hb hne he n
    obtain ⟨t,ht,hc,m,hm⟩ := ih _ (Finset.erase_ssubset hv) k
      (fun _ hu => h _ (Finset.mem_of_mem_erase hu))
    refine ⟨t,ht.trans (Finset.erase_subset ..),hc,m,?_⟩
    intro i
    rw [hm,← hk']
    have := Finset.sum_erase_add _ (fun z => (k z : ℤ)*z i) hv
    simpa [hk] using this

end VASS.Ordinary.Raw.Plane
