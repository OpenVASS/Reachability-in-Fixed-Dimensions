import Proofs.Upper.Farkas.Small

/-! Keeping the slack at the distinguished row positive suffices.
A difference of nonnegative coefficients bounded by C has absolute
value at most C. -/

namespace VASS.Linear

namespace Farkas

variable {I : Type} [Fintype I] {M : ℕ}

def parts (f : I → ℤ) : I ⊕ I → ℕ :=
  Sum.elim (fun i => (f i).toNat) (fun i => (-f i).toNat)

omit [Fintype I] in
theorem diff_parts (f : I → ℤ) : diff (parts f) = f := by
  funext i
  simp only [diff,parts,Sum.elim_inl,Sum.elim_inr]
  omega

theorem neg_dot (f a : I → ℤ) : dot f (fun i => -a i) = -dot f a := by
  simp [dot,Finset.sum_neg_distrib]

omit [Fintype I] in
theorem diff_bounded {x : I ⊕ I → ℕ} (h : Bounded M x) (i : I) :
    (diff x i).natAbs ≤ M := by
  have := h (.inl i)
  have := h (.inr i)
  unfold diff
  omega

end Farkas

open Farkas

variable {I J : Type} [Fintype I] [Fintype J] {M : ℕ} {A : J → I → ℤ} {b f : I → ℤ}

theorem Separates.small (h : Separates A b f) (hm : 1 ≤ M)
    (ha : Fits M A) (hb : ∀ i, (b i).natAbs ≤ M) :
    ∃ g, Separates A b g ∧ ∀ i, (g i).natAbs ≤
      box (2*Fintype.card I+(Fintype.card J+1)) (Fintype.card J+1) M := by
  let R : J ⊕ Unit → I ⊕ I → ℤ :=
    Sum.elim (fun j => both (fun i => -A j i)) (fun _ => both b)
  have hr : Fits M R := by
    rintro (j|j) (i|i)
    · simpa [R,both] using ha j i
    · simpa [R,both] using ha j i
    · exact hb i
    · simpa [R,both] using hb i
  have he (j) (x : I ⊕ I → ℕ) : read (R (.inl j)) x = -dot (diff x) (A j) :=
    (read_both _ _).trans (neg_dot _ _)
  have hp (x : I ⊕ I → ℕ) : read (R (.inr ())) x = dot (diff x) b := read_both b x
  have hk : 0 < read (R (.inr ())) (parts f) := by rw [hp,diff_parts];exact h.1
  have hx : ∀ j, 0 ≤ read (R j) (parts f) := by
    rintro (j|⟨⟩)
    · rw [he,diff_parts]
      exact neg_nonneg.mpr (h.2 j)
    · exact hk.le
  obtain ⟨u,hu,hu',hb'⟩ := strict_slack hr hm hx hk
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,← two_mul] at hb'
  rw [hp] at hu'
  refine ⟨diff u,⟨hu',fun j => ?_⟩,diff_bounded hb'⟩
  exact neg_nonneg.mp ((hu (.inl j)).trans (he j u).le)

theorem farkas_bound : FarkasBound := by
  intro I J _ _ M A b hm ha hb
  by_cases h : ∃ f, Separates A b f
  · obtain ⟨f,hf⟩ := h
    exact Or.inr (hf.small hm ha hb)
  obtain ⟨x,m,hx⟩ := (farkas_alternative A b).mpr h
  exact Or.inl (hx.small ha hb)

end VASS.Linear
