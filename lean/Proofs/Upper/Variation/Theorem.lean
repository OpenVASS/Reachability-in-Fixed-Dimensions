import Proofs.Upper.Variation.Fixed
import Proofs.Upper.Variation.Bounds
import Proofs.Upper.Room.Factors

namespace VASS.Ordinary.Raw.Reward

open Chain

variable {d L F D E B K M N R b r w : ℕ} {J : Journey d} {π : Price d}
    {i j k : Fin d} {σ : ℤ} {P Q : ℕ → ℕ → ℕ → ℕ → Prop}

open Bounds

theorem small_budget (hb : 6 ≤ B) (hd : 6 ≤ D) (hk : K ≤ B) (h : BothSmall r w B R) :
    K*(1+r)*(1+r+w) ≤ 2^(R+B^D) := by
  obtain ⟨hr,hw⟩ := h
  have h₁ : K ≤ 2^B := hk.trans (Gap.exp _)
  have h₂ : 1+r ≤ 2^(B+1) := by omega
  have h₃ : 1+r+w ≤ 2^(B+2) := by rw [pow_succ _ (B+1)];omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃).trans
  rw [← pow_add,← pow_add]
  have he : 6*B ≤ B^D := by
    apply (Nat.mul_le_mul_right B hb).trans
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact Gap.exp_mono (by omega)

theorem small_test (a e t : ℕ) : FactorTest BothSmall a e t := by
  obtain ⟨v,hv⟩ := Range.variation_rule
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (((h.elementary a).elementary v).add h).add (.const 6)
  refine ⟨b,?_⟩
  intro d J L π i j k σ _ hd hj _ _ _ hS hg D r
  let M := elementary a L
  have hM : L ≤ M := (Nat.le_add_right ..).trans (elementary_ge ..)
  have hD : elementary v M+L+6 ≤ D := hb L
  have hh := hv J π i j k σ M _ (hd.trans hM) (hj.mono hM) hS hg.1
  refine ⟨∅,by simp,?_⟩
  intro B R _ hB _ _ _ hp
  have hN := Gap.power (by omega : 0 < D) hB
  apply Range.fixed_model J (B^D) R (by omega) (by omega) hj.run
  intro u v h l
  exact (hh u v h l).trans (small_budget (by omega) (by omega) (by omega) hp)

theorem unequal_implication : UnequalImplication := by
  obtain ⟨a,e₀,ha⟩ := factor_implication
  refine ⟨a,e₀,?_⟩
  intro e t he
  rw [← ha e t he]
  refine ⟨fun h => (small_test a e t).combine h,?_⟩
  rintro ⟨c,hc⟩
  refine ⟨c,?_⟩
  intro d J L π i j k σ hL hd hj hk hs hr hS hg
  obtain ⟨g,hg,hg'⟩ := hc J L π i j k σ hL hd hj hk hs hr hS hg
  exact ⟨g,hg,fun B R hb hD hR hgap hp hu => hg' B R hb hD hR hgap hp (.inr hu)⟩

end VASS.Ordinary.Raw.Reward
