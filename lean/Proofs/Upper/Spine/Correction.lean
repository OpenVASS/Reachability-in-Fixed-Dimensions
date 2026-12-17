import Proofs.Upper.Spine.Balance

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Rounding Finset

variable {d l r D S P R W T Q : ℕ} {G : List (Arc d)} {J : Finset (Fin d)}
    {A : Spine d l r} {x y : Stocking d} {n : Fin l → Fin r → ℕ}
    {z : Fin (l+1) → Stocking d}

namespace Spine

variable {m : Fin l × Fin r → ℕ}

structure Fixed (A : Spine d l r) (D Q T S : ℕ) (n : Fin l → Fin r → ℕ)
    (x y : Stocking d) (m : Fin l × Fin r → ℕ) : Prop where
  exactMove : ∀ i, (y i : ℤ) - x i = ∑ k, (A.extra D Q k i + A.gain m k i)
  change : ∀ a, ((m a : ℤ) - old D T n a).natAbs ≤ Q*S^14
  size : ∀ a, m a ≤ 2*T*S^2

theorem correction (hs : Scale P R W S Q T) (ha : A.Valid G J S) (hb : A.Basis D)
    (hi : A.Ideal J D T S n z) (hx : Near T S Q x (z 0))
    (hy : Near T S Q y (z (Fin.last l))) (hc : A.Compatible D x y) :
    ∃ m, A.Fixed D Q T S n x y m := by
  have hd := hb.le ha
  obtain ⟨h,a,c,hh,hp,hm,he⟩ := hb
  let E := A.error D Q T n x y
  have hmem : InSpace (columns A.matrix c) E := by
    unfold InSpace
    rw [he]
    exact error_space ha hc
  have hk : correctionSize h S (Q*S^12) D ≤ Q*S^14 := by
    calc
      _ ≤ S*(S*(Q*S^12)) := Nat.mul_le_mul (hh.trans ha.dim)
        (Nat.mul_le_mul_left _ (Nat.div_le_self ..))
      _ = _ := by ring
  have ht := (hs.q_pow (show 14 ≤ 40 by decide)).trans hs.scale
  have ho (b) : T ≤ old D T n b :=
    (Nat.le_mul_of_pos_right _ (hi.counts _ _).1).trans (Nat.le_mul_of_pos_left _ hp)
  have bound (k) : correctionSize h S (Q*S^12) (modulus (columns A.matrix c) a) ≤
      old D T n (c k) := by rw [← hm];exact hk.trans (ht.trans (ho _))
  obtain ⟨m,_,hsmall,hfix,_⟩ := correct_counts A.matrix a c S (Q*S^12) E (old D T n)
    (hm ▸ hp) ha.minors hmem (fun i => by rw [← hm];exact error_mod hc i)
    (error_le hs ha ⟨h,a,c,hh,hp,hm,he⟩ hi hx hy) bound
  rw [← hm] at hsmall
  refine ⟨m,fun i => ?_,fun b => (hsmall b).trans hk,fun b => ?_⟩
  · have e := hfix i
    rw [sum_add_distrib,← read_eq,e]
    unfold E error
    ring
  · have he' := (hsmall b).trans (hk.trans (ht.trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := 2) hs.spos))))
    have h₁ : old D T n b ≤ T*S^2 := by
      calc
        _ ≤ S*(T*S) := Nat.mul_le_mul hd (Nat.mul_le_mul_left _ (hi.counts _ _).2)
        _ = _ := by ring
    rw [mul_assoc]
    omega

theorem Fixed.loss (hm : A.Fixed D Q T S n x y m)
    (hs : Scale P R W S Q T) (ha : A.Valid G J S) (hb : A.Basis D)
    (k : Fin l) (i : Fin d) :
    (A.extra D Q k i + A.gain m k i - A.gain (old D T n) k i).natAbs ≤ Q*S^17 := by
  rw [add_sub_assoc]
  apply (Int.natAbs_add_le ..).trans
  apply le_trans _ (hs.charge (show 16 < 17 by decide) Q)
  refine Nat.add_le_add ((per_visit hs ha hb k i).trans (hs.q_pow (by decide))) ?_
  rw [gain,gain,← sum_sub_distrib]
  apply sum_le (a := 15) ha.width
  intro j
  rw [← mul_sub,Int.natAbs_mul]
  calc
    _ ≤ S*(Q*S^14) := Nat.mul_le_mul (ha.minors.entry _ _) (hm.change _)
    _ = _ := by ring

end Spine
end VASS.Ordinary.Raw.Terminal
