import Proofs.Upper.PartialAdvance.Blend

/-! Borrow only on the omitted tests. Mix a fraction of the advanced
plan with the old assignment. The gain on the retained coordinates
depends only on their old mass. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}


theorem partial_advance : PartialAdvance := by
  obtain ⟨c,hc⟩ := advance_elementary
  refine ⟨c,fun d n M => ?_⟩
  intro E
  have hB : gainBound d (rayCost d n M) ≤ E := hc _ _ _
  have hE : 2 ≤ E := (Nat.le_add_left ..).trans ((gainBound.lower ..).trans hB)
  refine ⟨hE,?_⟩
  intro X I f S C T R cs ds x p α hr hm hn hs hd ha hp hα hα'
  have ht : T.card ≤ d := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  obtain ⟨r,t,h,hg⟩ := Credit.move ((gainBound.mono ht (rayCost.mono hn)).trans hB)
    hm hs hd ha hp hr
  let γ := α / (E : ℝ)
  have he : (1 : ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
  have he' : (0 : ℝ) < E := zero_lt_one.trans_le he
  have hγ : 0 ≤ γ := div_nonneg hα he'.le
  have hγ' : γ ≤ 1 := (div_le_one he').mpr (hα'.trans he)
  have hγE : γ * E = α := div_mul_cancel₀ _ he'.ne'
  obtain ⟨t',ht'⟩ := Credit.fraction h ha hp hγ hγ'
  rw [smul_smul,hγE] at ht'
  have hgain (i) (hi : i ∈ R) : 0 ≤ (scaled γ r).sum i := by
    have hn : i ∉ T \ R := fun h => (Finset.mem_sdiff.mp h).2 hi
    simpa [lending,hn] using ht'.supply.finish (hr hi)
  refine ⟨scaled γ r,t',ht',?_,hgain,?_⟩
  · intro i hi
    by_cases hh : i ∈ R
    · linarith only [mul_nonneg hα (hp.start hi),hgain i hh]
    have hu : i ∈ T \ R := Finset.mem_sdiff.mpr ⟨hi,hh⟩
    have hj := ht'.supply.finish hi
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,lending,if_pos hu] at hj
    linarith only [hj]
  · intro u hu i hi
    have hw : (E : ℝ) * (scaled γ r).sum i = α * r.sum i := by
      rw [sum_scaled,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_comm _ γ,hγE]
    rw [hw,← mul_add,mul_left_comm (E : ℝ)]
    exact mul_le_mul_of_nonneg_left (hg _ hu i hi) hα

end VASS.Linear.Ledger
