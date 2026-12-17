import Proofs.Upper.PaidDeletion.Price

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}

theorem fits_diff (hs : ∀ a, (e a).sound (Q a) D)
    (h : ∀ a, Holding.Revision (Q a) L (e a) (y a) (f a)) : fits Q f :=
  fun a => (h a).diff.subset.trans (hs a).subset

theorem fits_words (hs : ∀ a, (e a).sound (Q a) D) : fits Q (words e) :=
  fun a => (hs a).subset

variable [Fintype I] [Fintype K]

theorem individual (hs : ∀ a, (e a).sound (queries t a) D)
    (hr : ∀ a, Holding.Revision (queries t a) L (e a) (y a) (f a)) (a : K)
    (hp : 0 < pairing t f a) :
    ∃ (z : K → Holding d) (g : K → List (Arc d)),
      (∀ a, Holding.Revision (queries t a) L (e a) (z a) (g a)) ∧
      1 ≤ lengthSum g ∧ lengthSum g ≤ lengthSum f ∧ (∑ j, pairing t g j) = pairing t f a := by
  classical
  let z := fun j => if j = a then y j else e j
  let g := fun j => if j = a then f j else []
  have he : lengthSum g = (f a).length := by
    rw [lengthSum,Finset.sum_eq_single a]
    · simp [g]
    · intro j _ hj; simp [g,hj]
    · simp
  refine ⟨z,g,fun j => ?_,?_,?_,?_⟩
  · by_cases hj : j = a
    · simpa [z,g,hj] using hr j
    · simpa [z,g,hj] using Holding.Revision.stay (hs j) L
  · rw [he]
    apply List.length_pos_iff.mpr
    intro hz
    simp [pairing,hz] at hp
  · rw [he]
    exact Finset.single_le_sum (f:=fun j => (f j).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  · rw [Finset.sum_eq_single a]
    · simp [pairing,g]
    · intro j _ hj; simp [pairing,g,hj]
    · simp

end VASS.Ordinary.Travel.Pricing.Shorten
