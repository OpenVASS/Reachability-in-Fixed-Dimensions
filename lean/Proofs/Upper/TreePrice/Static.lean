import Proofs.Upper.TreePrice.Joint

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Finset Matrix

variable {d k l L B C D H M R E n p h : ℕ} {I J K O P N : Type}
  {S : Setup} {t : K → Term d I J} {c : K → Finset O}
  {A : K → O → Arc d → ℤ} {V : K → N → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {b θ : ℝ} {x : K → ℝ} {ρ : O → ℝ} {f : K → List (Arc d)}

variable [Fintype I] [Fintype O] [Fintype N] [Fintype P] [Fintype K]
  [DecidableEq K] {z : Finset O} {a : K}

theorem joint_static (hk : Fintype.card K ≤ S.coeff) (hb : S.removal ≤ S.coeff)
    (hz : ∀ a, c a ⊆ z) (hr : ∀ a, LocalRows S (t a) (c a) (A a) (V a) (U a) ρ b θ p M R) :
    Static t (joint z A V) U S.removal S.coeff θ := by
  have ho := fun a => (hr a).outside
  have hl {f : K → List (Arc d)} (hf : lengthSum f ≤ S.removal) (a : K) :
      (f a).length ≤ S.removal :=
    (single_le_sum (f:=fun a => (f a).length) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans hf
  refine ⟨hk,hb,fun a e he => (hr a).joint_bound z e he,fun a => (hr a).refined,?_,?_⟩
  · intro f hf hs he
    obtain ⟨ha,hv⟩ := joint_zero hz ho he
    simp only [pairing,fun a => (hr a).cancel (f a) (hf a) (hl hs a) (hv a)]
    simp only [dotProduct,readings]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum,← Int.cast_sum]
    change ρ i * (observe A f i : ℝ) = 0
    rw [ha]
    simp
  · intro f hf hs he hp
    obtain ⟨_,hv⟩ := joint_zero hz ho he
    apply sum_eq_zero
    intro a _
    have hh := (hr a).refine (f a) (hf a) (hl hs a) (hv a) (hp a)
    simp [normI,hh]

omit [Fintype I] [Fintype N] [Fintype O] in
theorem joint_private (t : K → Term d I J) (A : K → O → Arc d → ℤ)
    (V : K → N → Arc d → ℤ) (z : Finset O) (x : K → ℝ) (a : K) (i : N) :
    Linear.evaluate (column t (joint z A V) (.inr (a,i))) x =
      column t V i a * x a := by
  rw [Linear.evaluate,sum_eq_single a]
  · simp [joint,column]
  · intro a' _ h
    simp [joint,column,Ne.symm h]
  · simp

omit [Fintype I] in
theorem joint_imbalance (hz : ∀ a, c a ⊆ z)
    (ho : ∀ a, ∀ i ∉ c a, A a i = fun _ => 0)
    (t : K → Term d I J) (V : K → N → Arc d → ℤ) (hx : 0 ≤ x) :
    imbalance (column t (joint z A V)) x = imbalance (column t A) x + x ⬝ᵥ deviations t V := by
  rw [imbalance,imbalance,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · change (∑ i : ↥z, |Linear.evaluate (column t A i.val) x|) = _
    rw [← sum_subtype z (fun _ => Iff.rfl) (fun i => |Linear.evaluate (column t A i) x|)]
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [Linear.evaluate,column,fun a => ho a i (fun h => hi (hz a h))]
  · apply sum_congr rfl
    intro a _
    rw [deviations,Rays.cast_normI,mul_sum]
    exact sum_congr rfl fun i _ => by rw [joint_private,abs_mul,abs_of_nonneg (hx a),mul_comm]

end VASS.Ordinary.Travel.Pricing.Shorten
