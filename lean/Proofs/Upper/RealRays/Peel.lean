import Proofs.Upper.RealRays.Support

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {B M : ℕ}
    {x y : I → ℝ} {v : I → ℕ} {s : Finset I} {i : I} {r : ℝ}

theorem positive_ratio (hx : ∀ j, 0 ≤ x j) (hv : ∃ j, 0 < v j)
    (hs : ∀ j, x j = 0 → v j = 0) :
    ∃ (r : ℝ) (i : I), 0 < r ∧ 0 < x i ∧ r * v i = x i ∧ ∀ j, r * v j ≤ x j := by
  classical
  let s := Finset.univ.filter (fun i => 0 < v i)
  have hn : s.Nonempty := by
    obtain ⟨j,hj⟩ := hv
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image (fun j => x j / v j) hn
  have h₀ := (Finset.mem_filter.mp hi).2
  have hi' : 0 < (v i : ℝ) := by exact_mod_cast h₀
  have hp := lt_of_le_of_ne (hx i) fun e => h₀.ne' (hs i e.symm)
  refine ⟨_,i,div_pos hp hi',hp,div_mul_cancel₀ _ hi'.ne',?_⟩
  intro j
  by_cases h : 0 < v j
  · exact (le_div_iff₀ (show 0 < (v j : ℝ) by exact_mod_cast h)).mp
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · rw [Nat.eq_zero_of_not_pos h,Nat.cast_zero,mul_zero]
    exact hx j

theorem RealKernel.generate (hf : Fits M A) (h : RealKernel A x)
    (hs : ∀ j, x j ≠ 0 → j ∈ s) :
    Conic (NaturalRay A (box (Fintype.card I) (Fintype.card J) M)) x := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hx : x = 0
    · subst x
      exact .zero _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have h₀ : 0 < x i := lt_of_le_of_ne (h.1 i) (Ne.symm hi)
    obtain ⟨v,hv,hb,hp,hz⟩ := h.supported hf h₀
    obtain ⟨r,j,hr,hj,he,hle⟩ := positive_ratio h.1 hp hz
    let y := fun i => (v i : ℝ)
    have hk : RealKernel A (x-r • y) := by
      refine ⟨fun k => sub_nonneg.mpr (hle k),fun a => ?_⟩
      rw [evaluate_sub,h.2,(hv.real.scale hr.le).2,sub_zero]
    have hd (a) (ha : (x-r • y) a ≠ 0) : a ∈ s.erase j := by
      refine Finset.mem_erase.mpr ⟨?_,hs _ ?_⟩
      · rintro rfl
        exact ha (sub_eq_zero.mpr he.symm)
      · intro e
        exact ha (by simp [y,hz _ e,e])
    have h₁ := ih _ (Finset.erase_ssubset (hs _ hj.ne')) hk hd
    have h₂ : NaturalRay A (box (Fintype.card I) (Fintype.card J) M) y :=
      ⟨v,hv,hb,hp,rfl⟩
    simpa only [sub_add_cancel] using h₁.add ((Conic.single h₂).scale hr.le)

end VASS.Linear
