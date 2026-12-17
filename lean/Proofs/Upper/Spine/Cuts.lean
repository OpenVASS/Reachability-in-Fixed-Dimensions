import Proofs.Upper.Spine.Correction

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Rounding Finset

variable {d l r D S P R W T Q : ℕ} {G : List (Arc d)} {J : Finset (Fin d)}
    {A : Spine d l r} {x y : Stocking d} {n : Fin l → Fin r → ℕ}
    {z : Fin (l+1) → Stocking d}

namespace Spine

variable {m : Fin l × Fin r → ℕ}

def cut (A : Spine d l r) (x : Stocking d) (D Q : ℕ) (m : Fin l × Fin r → ℕ) :
    Fin (l+1) → Row d :=
  Fin.induction (motive := fun _ => Row d) (fun i => x i)
    (fun k u i => u i + (A.extra D Q k i + A.gain m k i))

theorem start (i : Fin d) : A.cut x D Q m 0 i = x i := by simp [cut]

theorem step (k : Fin l) (i : Fin d) : A.cut x D Q m k.succ i =
    A.cut x D Q m k.castSucc i + (A.extra D Q k i + A.gain m k i) := by simp [cut]

theorem Fixed.finish (hm : A.Fixed D Q T S n x y m) (i : Fin d) :
    A.cut x D Q m (Fin.last l) i = y i := by
  have he := telescoping (fun k => A.cut x D Q m k i)
  simp only [step,start,add_sub_cancel_left,← hm.exactMove] at he
  omega

theorem Fixed.close (hm : A.Fixed D Q T S n x y m) (hs : Scale P R W S Q T)
    (ha : A.Valid G J S) (hb : A.Basis D) (hi : A.Ideal J D T S n z)
    (hx : Near T S Q x (z 0)) (k : Fin (l+1)) (i : Fin d) :
    (A.cut x D Q m k i - (T : ℤ)*z k i).natAbs ≤ Q*S^10 + k.val*(Q*S^17) := by
  induction k using Fin.induction with
  | zero => simpa only [start,Fin.val_zero,zero_mul,add_zero] using hx i
  | succ k ih =>
    have he := hm.loss hs ha hb k i
    rw [hi.move] at he
    have ee : A.cut x D Q m k.succ i - (T : ℤ)*z k.succ i =
        (A.cut x D Q m k.castSucc i - (T : ℤ)*z k.castSucc i) +
        (A.extra D Q k i + A.gain m k i - ((T : ℤ)*z k.succ i - (T : ℤ)*z k.castSucc i)) := by
      rw [step]
      ring
    rw [ee,Fin.val_succ,Nat.succ_mul,← Nat.add_assoc]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add ih he)

theorem Fixed.margin (hm : A.Fixed D Q T S n x y m) (hs : Scale P R W S Q T)
    (ha : A.Valid G J S) (hb : A.Basis D) (hi : A.Ideal J D T S n z)
    (hx : Near T S Q x (z 0)) (k : Fin (l+1)) (i : Fin d) (hj : i ∈ J) :
    (Q : ℤ) + (↑(S^2) : ℤ) ≤ A.cut x D Q m k i := by
  have h₁ : k.val*(Q*S^17) ≤ Q*S^18 := by
    calc
      _ ≤ S*(Q*S^17) := Nat.mul_le_mul_right _ (le_trans (Nat.le_of_lt_succ k.isLt) ha.count)
      _ = _ := by ring
  have h₂ := (hm.close hs ha hb hi hx k i).trans
    ((Nat.add_le_add (hs.q_pow (show 10 ≤ 18 by decide)) h₁).trans
      (hs.charge (show 18 < 19 by decide) Q))
  have h₃ := hs.absorb (show 19 < 40 by decide)
  have h₄ := hs.charge (show 0 < 19 by decide) Q
  rw [pow_zero,mul_one] at h₄
  have h₅ := hs.q_large (show 2 ≤ 128 by decide)
  have h₆ : (T : ℤ) ≤ (T : ℤ)*z k i := by
    exact_mod_cast Nat.le_mul_of_pos_right T (hi.positive k i hj)
  omega

theorem inactive (ha : A.Valid G J S) (hf : A.Safe J x) {i : Fin d} (hj : i ∉ J)
    (D Q : ℕ) (m : Fin l × Fin r → ℕ) (k : Fin l) :
    A.cut x D Q m k.succ i - effect (A.path k) i = A.cut x D Q m k.castSucc i ∧
    (∀ q w, Walk (A.graph k) (A.node k.castSucc) w q →
        0 ≤ A.cut x D Q m k.castSucc i + effect w i) ∧
    Legal {i} (A.cut x D Q m k.castSucc) (A.path k) := by
  obtain ⟨b,h⟩ := hf
  obtain ⟨e,f⟩ := h i hj
  have he (t : Fin (l+1)) : A.cut x D Q m t i = b t i := by
    induction t using Fin.induction with
    | zero => rw [start,e]
    | succ j ih =>
      simp only [step,ih,(f j).1,extra,gain,matrix,(ha.inactive j i hj).1,
        (ha.inactive j i hj).2,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  refine ⟨by rw [he,he,(f k).1,add_sub_cancel_right],fun q w hw => ?_,?_⟩
  · rw [he];exact (f k).2.1 q w hw
  · intro u v hv j hj'
    obtain rfl := mem_singleton.mp hj'
    rw [he]
    exact (f k).2.2 _ _ hv _ (mem_singleton_self _)

end Spine
end VASS.Ordinary.Raw.Terminal
