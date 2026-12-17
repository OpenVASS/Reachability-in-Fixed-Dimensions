import Proofs.Upper.Linear.Affine
import Proofs.Upper.Linear.Decompose

/-! A coefficient-only bound, linear in the size of the right side.
It is useful without any information on the individual minors. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {δ M : ℕ}

theorem RayBound.signed (h : RayBound A δ) : RelationBound A δ := by
  intro x hx hn
  obtain ⟨v,hv,hs,hb,i,hi⟩ := h x hx hn
  refine ⟨fun j => (v j : ℤ),hv,fun j hj => ?_,fun j => ?_,i,?_⟩
  · simp [hs j hj]
  · simpa using hb j
  · simp [hi.ne']

theorem Fits.rays [Fintype J] (h : Fits M A) :
    RayBound A (box (Fintype.card I) (Fintype.card J) M) := by
  classical
  intro x hx hn
  by_cases hb : ∀ i, x i ≤ box (Fintype.card I) (Fintype.card J) M
  · exact ⟨x,hx,fun _ e => e,hb,hn⟩
  push Not at hb
  obtain ⟨i,hi⟩ := hb
  obtain ⟨v,hv,hk,hp,he⟩ := direction_at h (x := x) (fun j => by rw [hx j];simp) hi
  exact ⟨v,hk,fun j hj => Nat.eq_zero_of_le_zero ((he j).trans hj.le),hv,i,hp⟩

omit [Fintype I] in
theorem Fits.units [DecidableEq J] (h : Fits M A) (hm : 1 ≤ M) :
    Fits M (withUnits A) := by
  rintro j (i|i|i)
  · exact h _ _
  · simp only [withUnits,Sum.elim_inr,Sum.elim_inl]
    split <;> simp [hm]
  · simp only [withUnits,Sum.elim_inr]
    split <;> simp [hm]

def coefficientFactor (d m M : ℕ) :=
  m*((d+2*m)*box (d+2*m) m M)

theorem linear_rhs [Fintype J] (h : Fits M A) (hm : 1 ≤ M) {R : ℕ} {x : I → ℕ}
    (hx : SmallReadings R A x) :
    ∃ r : I → ℕ, (∀ i, r i ≤ x i) ∧ (∀ j, read (A j) r = read (A j) x) ∧
      Bounded (R * coefficientFactor (Fintype.card I) (Fintype.card J) M) r := by
  classical
  obtain ⟨r,hr,he,hb⟩ := affine_base_bound _ A x (h.units hm).rays.signed
  rw [Fintype.card_sum,Fintype.card_sum,← two_mul] at hb
  have hs : (∑ j, (read (A j) x).natAbs) ≤ Fintype.card J*R := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => R) (fun j _ => hx j))
    simp
  refine ⟨r,hr,he,hb.mono ?_⟩
  unfold coefficientFactor
  rw [← Nat.mul_assoc R,Nat.mul_comm R (Fintype.card J)]
  exact Nat.mul_le_mul_right _ hs

end VASS.Linear
