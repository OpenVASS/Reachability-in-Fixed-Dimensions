import Statements.FaceGrowth
import Proofs.Upper.OmitTests.Safe

/-! Hold back half of the silent component. This leaves the retained
readings unchanged and still covers all omitted debits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L t : ℕ} {B : ℝ} {b : Stock d}


theorem hold_ray : HoldRay := by
  intro d t K T R x p hx hp ht ho hr
  obtain ⟨h,hh,he,_⟩ := hr
  let b : Stock d := (2 : ℝ)⁻¹ • h
  have hb : b ∈ silentSpace K R := Submodule.smul_mem _ _ hh
  have hd : 4 * travel T p ≤ (t : ℝ) * travel T p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (travel_nonneg _ _)
  have hs (i) (hi : i ∈ T \ R) :
      (t : ℝ) * travel T p ≤ 4 * b i ∧ (t : ℝ) * travel T p ≤ 4 * (x i - b i) := by
    have hk := he i
    have hx' := ho i hi
    have hu := le_abs_self (x i - h i)
    have hv := neg_le_abs (x i - h i)
    simp only [b,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith only [hk,hx',hu,hv,hd,travel_nonneg T p]
  have hf : FreeOrder (T \ R) (x-b) p := by
    apply FreeOrder.of_expense
    intro i hi
    apply (le_travel (Finset.mem_sdiff.mp hi).1 p).trans
    rw [Pi.sub_apply]
    linarith only [hd,(hs i hi).2]
  refine ⟨b,hb,K.sub_mem hx hb.1,fun i hi => (hs i hi).1,fun i hi => (hs i hi).2,?_,hf⟩
  intro u hu i hi
  by_cases hm : i ∈ R
  · rw [Pi.sub_apply,hb.2 i hm,sub_zero]
    exact hp u hu i hi
  exact hf.paid u hu i (Finset.mem_sdiff.mpr ⟨hi,hm⟩)

namespace Held

theorem nonneg (h : Held K T R t x p b) (hi : i ∈ T) : 0 ≤ b i := by
  by_cases hr : i ∈ R
  · rw [h.direction.2 _ hr]
  have he := h.large i (Finset.mem_sdiff.mpr ⟨hi,hr⟩)
  have hv := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (travel_nonneg T p)
  linarith only [he,hv]

theorem restore (h : Held K T R t x p b) (he : Preserves p q)
    (hp : Ledger.Paid R x q) :
    Ledger.Paid T (x-b) q ∧ ∀ u, u <+: q → ∀ i ∈ T, b i ≤ x i + u.sum i := by
  have hr : Ledger.Paid R (x-b) q := by
    intro u hu i hi
    rw [Pi.sub_apply,h.direction.2 _ hi,sub_zero]
    exact hp u hu i hi
  have ht := h.safe.restore he hr
  refine ⟨ht,?_⟩
  intro u hu i hi
  have hv := ht _ hu i hi
  rw [Pi.sub_apply] at hv
  linarith only [hv]

theorem delay (h : Held K T R t x p b) (he : Preserves p (q++r))
    (hp : Ledger.Paid R x q) :
    Ledger.Paid T (x-b) q ∧ ∀ u, u <+: q → ∀ i ∈ T, b i ≤ x i + u.sum i := by
  have ht : Ledger.Paid T (x-b) q := by
    intro u hu i hi
    by_cases hr : i ∈ R
    · rw [Pi.sub_apply,h.direction.2 _ hr,sub_zero]
      exact hp _ hu _ hr
    exact (h.safe.replace he).paid _ (List.prefix_append_of_prefix hu) i
      (Finset.mem_sdiff.mpr ⟨hi,hr⟩)
  refine ⟨ht,?_⟩
  intro u hu i hi
  have hv := ht _ hu i hi
  rw [Pi.sub_apply] at hv
  linarith only [hv]

/-- The borrowed amount can vary at each cut. The comparison is with
an actual word having the same total and a dominated variation. -/
theorem loan (h : Held K T R t x p b) (he : Preserves p q)
    (hp : Ledger.Paid R x q) (hs : Preserves q r)
    (hc : ∀ u, u <+: r → ∃ v, v <+: q ∧ ∀ i ∈ T, v.sum i - u.sum i ≤ b i) :
    Preserves p r ∧ Ledger.Paid T x r := by
  refine ⟨he.trans hs,?_⟩
  intro u hu i hi
  obtain ⟨v,hv,hb⟩ := hc _ hu
  linarith only [(h.restore he hp).2 _ hv i hi,hb i hi]

end Held
end VASS.Ordinary.Raw.Terminal.Redemption
