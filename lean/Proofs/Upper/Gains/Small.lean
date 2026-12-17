import Proofs.Upper.Gains.Eliminate
import Proofs.Upper.Box.Slacks

/-! Coefficient bounds independent of the number of constraints
introduced during elimination. Rescale a solution of the original
system with explicit slacks, keeping all required coordinates positive. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {M : ℕ}

theorem Gains.small {x : J → ℕ} (hx : Gains A x) (h : Fits M A) (hm : 1 ≤ M) :
    ∃ u, Gains A u ∧ Bounded ((Fintype.card J+Fintype.card I) *
      box (Fintype.card J+Fintype.card I) (Fintype.card I) M) u := by
  classical
  let R := fun i j => A j i
  let z : J ⊕ I → ℕ := Sum.elim x (fun i => (read (R i) x).toNat)
  have hz : Kernel (slacks R) z := by
    intro i
    rw [read_slacks]
    change read (R i) x - ((read (R i) x).toNat : ℤ) = 0
    rw [Int.toNat_of_nonneg (hx i).le,sub_self]
  have hs : Fits M (slacks R) := by
    rintro i (j|j)
    · exact h j i
    · simp only [slacks,Sum.elim_inr]
      split <;> simp [hm]
  obtain ⟨u,hu,hp,hb⟩ := hs.rays.strict z hz
  rw [Fintype.card_sum] at hb
  refine ⟨fun j => u (.inl j),fun i => ?_,fun j => hb (.inl j)⟩
  have he := hu i
  rw [read_slacks] at he
  have hi : 0 < u (.inr i) := (hp _).mpr (by
    change 0 < (read (R i) x).toNat
    have : 0 < read (R i) x := hx i
    omega)
  exact (show (0 : ℤ) < u (.inr i) by exact_mod_cast hi).trans_le (sub_eq_zero.mp he).ge

theorem Obstructs.small {y : I → ℕ} (hy : Obstructs A y) (h : Fits M A) (hm : 1 ≤ M) :
    ∃ u, Obstructs A u ∧ Bounded (box (Fintype.card I+Fintype.card J)
      (Fintype.card J) M) u := by
  let R := fun j i => -A j i
  have hf : Fits M R := fun j i => by simpa [R] using h j i
  have he (j) (x : I → ℕ) : read (R j) x = -read (A j) x := by
    simp [R,read,Finset.sum_neg_distrib]
  obtain ⟨i,hi⟩ := hy.1
  obtain ⟨v,hv,hp,hb⟩ := small_inequalities hf hm y (fun j =>
    (he j y).symm ▸ neg_nonneg.mpr (hy.2 j)) i hi
  refine ⟨v,⟨⟨i,hp⟩,fun j => ?_⟩,hb⟩
  exact neg_nonneg.mp ((hv j).trans (he j v).le)

theorem small_alternative : SmallAlternative := by
  intro I J _ _ M A hm hf
  by_cases h : ∃ y, Obstructs A y
  · obtain ⟨y,hy⟩ := h
    exact Or.inr (hy.small hf hm)
  obtain ⟨x,hx⟩ := (gain_alternative A).mpr h
  exact Or.inl (hx.small hf hm)

end VASS.Linear
