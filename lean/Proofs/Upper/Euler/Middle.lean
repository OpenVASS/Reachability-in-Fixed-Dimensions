import Proofs.Upper.Euler.Legal

namespace VASS.Ordinary

variable {d p q r n m V : ℕ} {G P Q t u v w g : List (Arc d)} {a : Arc d}
    {S : Finset (Fin d)} {x y : Row d}

theorem Legal.buffered (hu : w ⊆ G) (hv : BoundUpdates G V)
    (hs : ∀ i ∈ S, (V*w.length : ℕ) ≤ x i)
    (ht : ∀ i ∈ S, (V*w.length : ℕ) ≤ x i + n*effect w i) : Legal S x (Ordinary.copies w n) := by
  induction n generalizing x with
  | zero =>
    intro _ _ he i hi
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
    simp only [effect_nil,add_zero]
    exact (Int.natCast_nonneg _).trans (hs i hi)
  | succ n ih =>
    rw [copies_succ]
    refine (Legal.by_length hu hv hs).append (ih ?_ ?_)
    · intro i hi
      have he := ht i hi
      rw [Int.natCast_succ,add_mul,one_mul] at he
      rw [Pi.add_apply]
      rcases le_total 0 (effect w i) with h | h
      · exact (hs i hi).trans (le_add_of_nonneg_right h)
      have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) h
      omega
    · intro i hi
      have he := ht i hi
      rw [Int.natCast_succ,add_mul,one_mul] at he
      rw [Pi.add_apply];omega

namespace Euler

theorem three (hv : BoundUpdates G V) (hw : w ⊆ G)
    (hp : Legal S x P) (hq : Legal S x (back Q))
    (hg : ∀ i ∈ S, 1 ≤ effect P i ∧ effect Q i ≤ -1)
    (hz : Restores S (P ++ w ++ Q)) (hn : V * w.length ≤ n) :
    Legal S x (copies P n ++ copies w n ++ copies Q n) := by
  have hstock (i) (hi : i ∈ S) : 0 ≤ x i := hp.start _ hi
  have endstock (i) (hi : i ∈ S) :
      (x + effect (copies P n)) i + n*effect w i = x i + n*(-effect Q i) := by
    have he := hz i hi
    rw [effect_append,effect_append] at he
    rw [Pi.add_apply,effect_copies,add_assoc,← mul_add,show effect P i + effect w i =
      -effect Q i by omega]
  have big (i) (hi : i ∈ S) (z : ℤ) (he : 1 ≤ z) : (V*w.length : ℕ) ≤ x i + n*z :=
    (Int.ofNat_le.mpr hn).trans ((le_mul_of_one_le_right (Int.natCast_nonneg n) he).trans
      (le_add_of_nonneg_left (hstock _ hi)))
  refine Legal.append (Legal.append (hp.copies (fun i hi => le_trans (by decide : (0 : ℤ) ≤ 1) (hg i hi).1) n)
    (Legal.buffered hw hv ?_ ?_)) ?_
  · intro i hi
    rw [Pi.add_apply,effect_copies]
    exact big _ hi _ (hg i hi).1
  · intro i hi
    rw [endstock i hi]
    exact big _ hi _ (by have := (hg i hi).2;omega)
  · have hb := (hq.copies (fun i hi => by rw [effect_back];have := (hg i hi).2;omega) n).reverse
    rw [← back_copies,back_back] at hb
    apply hb.increase
    intro i hi
    rw [Pi.add_apply,effect_back,effect_copies,← mul_neg,Pi.add_apply,effect_append,effect_copies w,
      ← add_assoc]
    exact (endstock i hi).ge

end Euler
end VASS.Ordinary
