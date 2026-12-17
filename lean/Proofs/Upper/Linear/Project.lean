import Proofs.Upper.Linear.Peel

/-! Retain specified coordinates of an integral kernel element. The
result is coordinatewise smaller and the bound is linear in the total
of the retained coordinates. Repeated observations are permitted. -/

namespace VASS.Linear

variable {I J K : Type} [Fintype I] [Fintype K] {A : J → I → ℤ} {δ : ℕ}

omit [Fintype I] in
theorem projected_zero (p : K → I) (x : I → ℕ) (h : ∑ j, x (p j) = 0) (j : K) :
    x (p j) = 0 := by
  have he := Finset.single_le_sum (f := fun k => x (p k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact Nat.eq_zero_of_le_zero (he.trans h.le)

theorem RayBound.project (h : RayBound A δ) (p : K → I) (x : I → ℕ) (hx : Kernel A x) :
    ∃ r : I → ℕ, Kernel A r ∧ (∀ i, r i ≤ x i) ∧ (∀ j, r (p j) = x (p j)) ∧
      Bounded ((∑ j, x (p j)) * (Fintype.card I * δ)) r := by
  by_cases he : ∑ j, x (p j) = 0
  · exact ⟨_,.zero _,fun _ => Nat.zero_le _,fun j => (projected_zero p x he j).symm,
      fun _ => Nat.zero_le _⟩
  rcases h.reduce hx with hb | ⟨v,hv,hb,⟨k,hk⟩,hs⟩
  · exact ⟨x,hx,fun _ => le_rfl,fun _ => rfl,hb.mono
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he))⟩
  let y := fun i => x i - v i
  have hy : Kernel A y := fun j => by rw [show read (A j) y = _ from read_sub _ hs,hx j,hv j,sub_zero]
  have es : ∀ i, y i + v i = x i := fun i => Nat.sub_add_cancel (hs i)
  have he' : ∑ i, y i < ∑ i, x i :=
    Finset.sum_lt_sum (fun _ _ => Nat.sub_le ..)
      ⟨k,Finset.mem_univ k,by have := es k;omega⟩
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := h.project p y hy
  have ec : (∑ j, y (p j)) + ∑ j, v (p j) = ∑ j, x (p j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => es _
  by_cases e : ∑ j, v (p j) = 0
  · refine ⟨r,hr,fun i => (h₁ i).trans (Nat.sub_le ..),fun j => ?_,?_⟩
    · rw [h₂,← es (p j),projected_zero p v e j,Nat.add_zero]
    · rw [← ec,e,Nat.add_zero];exact h₃
  · refine ⟨_,hr.add hv,fun i => (Nat.add_le_add_right (h₁ i) _).trans (es i).le,
      fun j => ?_,?_⟩
    · rw [h₂,es]
    · rw [← ec,Nat.add_mul]
      have hic : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨k⟩
      exact h₃.add (hb.mono ((Nat.le_mul_of_pos_left _ hic).trans
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e))))
termination_by ∑ i, x i

end VASS.Linear
