import Proofs.Upper.Dual.Encoding
import Proofs.Upper.Linear.Read

/-! A signed multiplier for each equation and a nonnegative multiplier
for each strict output. The remaining slack is the coefficient at the
corresponding independent variable. -/

namespace VASS.Linear

namespace Dual

variable {I J T : Type} [Fintype J] [Fintype T] [DecidableEq T]
    {L : J → I → ℤ} {O : T → I → ℤ} {g : J ⊕ T → ℤ} {B M : ℕ}

theorem certificate (h : Separates (column L O) target g)
    (hg : ∀ a, (g a).natAbs ≤ B) (hl : Fits M L) (ho : Fits M O) :
    ∃ μ α β, Certificate L O μ α β ∧ (∀ j, (μ j).natAbs ≤ B) ∧
      Bounded ((Fintype.card J+Fintype.card T)*(B*M)) α ∧ Bounded B β := by
  let a (i : I) := ∑ j, g (.inl j)*L j i
  let b (i : I) := ∑ t, g (.inr t)*O t i
  let α i := (-(a i+b i)).toNat
  let β t := (g (.inr t)).toNat
  have he (i : I) : a i+b i ≤ 0 := coeff L O h i
  have ha (i : I) : (α i : ℤ) = -(a i+b i) := Int.toNat_of_nonneg (neg_nonneg.mpr (he i))
  have hb (t) : (β t : ℤ) = g (.inr t) := Int.toNat_of_nonneg (nonnegative L O h t)
  refine ⟨fun j => -g (.inl j),α,β,⟨?_,?_⟩,fun j => ?_,fun i => ?_,fun t => ?_⟩
  · obtain ⟨t,ht⟩ := positive L O h
    exact ⟨t,by have := hb t;omega⟩
  · intro i
    simp only [ha,hb,neg_mul,Finset.sum_neg_distrib]
    change -a i = -(a i+b i) + b i
    omega
  · rw [Int.natAbs_neg];exact hg _
  · have ha' := sum_abs_le (M := B*M) (fun j => g (.inl j)*L j i) Finset.univ
      (fun j => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hg _) (hl j i))
    have hb' := sum_abs_le (M := B*M) (fun t => g (.inr t)*O t i) Finset.univ
      (fun t => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (hg _) (ho t i))
    rw [Finset.card_univ] at ha' hb'
    have hh := (Int.natAbs_add_le (a i) (b i)).trans (Nat.add_le_add ha' hb')
    rw [Nat.add_mul]
    have := ha i
    omega
  · have := hg (.inr t)
    have := hb t
    omega

end Dual

open Dual

theorem strict_alternative : StrictAlternative := by
  classical
  intro I J T _ _ _ L O M hm hl ho d r t B
  have he := farkas_bound M (column L O) target hm (column_fits L O hm hl ho)
    (target_fits hm)
  simp only [Fintype.card_sum] at he
  rcases he with ⟨x,q,hx,hb,_⟩ | ⟨g,hg,hb⟩
  · exact .inl ⟨_,primal L O hx,fun i => hb (.inl i)⟩
  · exact .inr (certificate hg hb hl ho)

end VASS.Linear
