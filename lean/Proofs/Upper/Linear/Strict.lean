import Proofs.Upper.Linear.Peel
import Proofs.Upper.Linear.Directions

/-! A small generator can be required to hit a specified positive
coordinate. Sum these generators to preserve the entire support. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {δ : ℕ}

theorem RayBound.hit (h : RayBound A δ) (x : I → ℕ) (hx : Kernel A x) (i : I) (hp : 0 < x i) :
    ∃ u, Kernel A u ∧ (∀ j, x j = 0 → u j = 0) ∧ 0 < u i ∧ Bounded δ u := by
  obtain ⟨v,hv,hs,hb,hv'⟩ := h x hx ⟨i,hp⟩
  by_cases he : 0 < v i
  · exact ⟨v,hv,hs,he,hb⟩
  obtain ⟨j,hj,hr⟩ := least_ratio_nat x hv'
  have hxj : 0 < x j := Nat.pos_of_ne_zero fun e => hj.ne' (hs j e)
  let y := fun k => v j*x k - x j*v k
  have hxy : ∀ k, x k = 0 → y k = 0 := fun k hk => by simp [y,hk]
  have hd := support_drop hxy hxj (by simp [y,Nat.mul_comm])
  have hyp : 0 < y i := by
    simp only [y,Nat.eq_zero_of_not_pos he,Nat.mul_zero,Nat.sub_zero]
    exact Nat.mul_pos hj hp
  obtain ⟨u,hu,hu₀,hu₁,hu₂⟩ := h.hit y (kernel_nat_diff hx hv hr) i hyp
  exact ⟨u,hu,fun k hk => hu₀ k (hxy k hk),hu₁,hu₂⟩
termination_by (support x).card

theorem RayBound.strict (h : RayBound A δ) (x : I → ℕ) (hx : Kernel A x) :
    ∃ u, Kernel A u ∧ (∀ i, 0 < u i ↔ 0 < x i) ∧ Bounded (Fintype.card I * δ) u := by
  obtain ⟨u,hu,h₀,h₁,h₂⟩ := assemble (A := A) (B := δ) (W := {i | x i = 0}) (support x)
    (fun i hi => h.hit x hx i ((mem_support _).mp hi))
  refine ⟨u,hu,fun i => ⟨fun he => ?_,fun he => h₁ i ((mem_support _).mpr he)⟩,
    h₂.mono (Nat.mul_le_mul_right _ (Finset.card_le_univ _))⟩
  exact Nat.pos_of_ne_zero fun e => he.ne' (h₀ i e)

end VASS.Linear
