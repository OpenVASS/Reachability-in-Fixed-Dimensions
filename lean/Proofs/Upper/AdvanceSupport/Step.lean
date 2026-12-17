import Proofs.Upper.AdvanceSupport.Phase

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

namespace Advance

theorem step (h : Advance f C T b 0 cs ds p r₁ t₁)
    (g : Advance f C T (ε • (b+r₁.sum)) 0 cs es p r₂ t₂)
    (he : 1 ≤ ε) (n : ℕ) :
    ∃ r t, Advance f C T b 0 cs (ds++es) p r t ∧ ∀ i ∈ T,
      (1 ≤ r₁.sum i ∨ 1 ≤ (ε+1)^n * r₂.sum i) → 1 ≤ (ε+1)^(n+1) * r.sum i := by
  have h₀ : 0 ≤ ε := zero_le_one.trans he
  have hm : 0 < ε+1 := by linarith
  let β := (ε+1)⁻¹
  have hb : 0 ≤ β := (inv_pos.mpr hm).le
  have ha : β*ε + β = 1 := by rw [← mul_add_one,inv_mul_cancel₀ hm.ne']
  obtain ⟨t,ht⟩ := h.mix g (mul_nonneg hb h₀) hb ha rfl
  refine ⟨_,t,ht,fun i hi hf => ?_⟩
  have hx : 1 ≤ (ε+1)^n := one_le_pow₀ (by linarith)
  rw [List.sum_append,sum_scaled,sum_scaled,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc β ε,← mul_add,pow_succ,mul_assoc,
    ← mul_assoc (ε+1) β,mul_inv_cancel₀ hm.ne',one_mul,mul_add]
  rcases hf with h₁|h₂
  · exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hx
      (one_le_mul_of_one_le_of_one_le he h₁))
      (mul_nonneg (zero_le_one.trans hx) (g.gain hi))
  · exact le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans hx)
      (mul_nonneg h₀ (h.gain hi))) h₂

theorem next (h : Advance f C T b 0 cs ds p r t) (he : 1 ≤ r.sum i)
    (hk : ∀ j ∈ T \ R, (B : ℝ) ≤ b j) :
    let c := ((B : ℝ)+1) • (b+r.sum)
    (∀ j ∈ T, 0 ≤ c j) ∧ ∀ j ∈ T \ R.erase i, (B : ℝ) ≤ c j := by
  have hB : 0 ≤ (B : ℝ) := Nat.cast_nonneg _
  have hm : 1 ≤ (B : ℝ)+1 := le_add_of_nonneg_left hB
  have hp (j) (hj : j ∈ T) := add_nonneg (h.supply.start hj) (h.gain hj)
  refine ⟨fun j hj => mul_nonneg (zero_le_one.trans hm) (hp j hj),?_⟩
  intro j hj
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
  by_cases hji : j = i
  · subst j
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (zero_le_one.trans hm)
        (le_add_of_nonneg_of_le (h.supply.start hj) he))
  have hr : j ∈ T \ R := Finset.mem_sdiff.mpr
    ⟨hj,fun h' => hn (Finset.mem_erase.mpr ⟨hji,h'⟩)⟩
  exact ((hk j hr).trans (le_add_of_nonneg_right (h.gain hj))).trans
    (le_mul_of_one_le_left (hp j hj) hm)

end Advance
end VASS.Linear.Ledger
