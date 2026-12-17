import Statements.Bridge
import Proofs.Upper.Axes.Modulus
import Proofs.Upper.Access.Closed

/-! Cross one coordinate in steps of size D. A repeated negative
walk stays deep at all joins because the final requested value is deep.
Intermediate deficits inside each individual copy are charged separately. -/

namespace VASS.Ordinary.Axis

variable {d V D L p B : ℕ} {G : List (Arc d)} {Q : Finset ℕ}
    {x : Config d} {i : Fin d}

theorem quotient {x y : ℕ} (hd : 0 < D) (hx : x ≤ B) (hy : y ≤ B)
    (he : (x : ℤ) ≡ y [ZMOD (D : ℤ)]) :
    ∃ n : ℕ, n ≤ B ∧ ∃ neg : Bool, (y : ℤ) = x + (n : ℤ)*oriented neg D := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  have hn : k.natAbs ≤ B := by
    have hs := congrArg Int.natAbs hk
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hs
    exact (Nat.le_mul_of_pos_left _ hd).trans (hs.ge.trans (by omega))
  refine ⟨k.natAbs,hn,?_⟩
  by_cases h : 0 ≤ k
  · refine ⟨false,?_⟩
    rw [show (k.natAbs : ℤ) = k by omega]
    change (y : ℤ) = x+k*D
    rw [mul_comm]
    omega
  · refine ⟨true,?_⟩
    rw [show (k.natAbs : ℤ) = -k by omega]
    change (y : ℤ) = x+(-k)* -(D : ℤ)
    rw [neg_mul_neg,mul_comm]
    omega

theorem repeated (hb : Depth.DataBound G Q V) (h : Axis G p D L)
    (hp : x.pc = p) (hx : Depth.Deep (V*L) x) {t : ℕ} (ht : V*L ≤ t)
    (n : ℕ) (neg : Bool) (he : (t : ℤ) = x.stock i + (n : ℤ)*oriented neg D) :
    ∃ w z, Run G x w z ∧ z.pc = p ∧ w.length ≤ n*L ∧
      z.stock i = t ∧ ∀ j, j ≠ i → z.stock j = x.stock j := by
  induction n generalizing x with
  | zero =>
    simp only [Int.natCast_zero,zero_mul,add_zero,Int.ofNat_inj] at he
    exact ⟨[],x,.nil _,hp,Nat.zero_le _,he.symm,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,hl,hc⟩ := h i neg
    have h₀ : Depth.Deep (0+V*u.length) x := by
      rw [Nat.zero_add]
      exact fun j => (Nat.mul_le_mul_left V hl).trans (hx j)
    have hu' : Walk G x.pc u p := by rwa [hp]
    obtain ⟨y,hy,hq,_⟩ := Depth.pay hu' hb h₀
    have hi : (y.stock i : ℤ) = x.stock i + oriented neg D := by
      rw [hy.effect_eq,hc,if_pos rfl]
    have ho (j) (hj : j ≠ i) : y.stock j = x.stock j := by
      apply Int.ofNat_inj.mp
      rw [hy.effect_eq,hc,if_neg hj,add_zero]
    have h₁ : (t : ℤ) = y.stock i + (n : ℤ)*oriented neg D := by
      rw [he,hi,Int.natCast_succ,add_mul,one_mul]
      omega
    have h₂ : Depth.Deep (V*L) y := by
      intro j
      by_cases hj : j = i
      · subst j
        have := hx i
        cases neg <;> simp only [oriented,Bool.false_eq_true,↓reduceIte,mul_neg] at hi h₁
        · omega
        · have := Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg D)
          omega
      rw [ho j hj]
      exact hx j
    obtain ⟨v,z,hv,hz,hv',ht',hg⟩ := ih hq h₂ h₁
    refine ⟨_,z,hy.append hv,hz,?_,ht',fun j hj => (hg j hj).trans (ho j hj)⟩
    rw [List.length_append,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add hv' hl

end VASS.Ordinary.Axis
