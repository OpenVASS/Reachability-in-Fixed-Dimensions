import Proofs.Upper.PartialAdvance.Mix

/-! A tested coordinate that starts at zero sees a nonnegative gain.
On the other coordinates the auxiliary stock starts above the cost of
a whole small plan. After paying one section it can be used again. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Credit

theorem gain (h : Advance f C T b x cs ds p r t) (hi : i ∈ T) (hx : x i = 0) :
    0 ≤ r.sum i := by
  simpa only [Pi.add_apply,hx,zero_add] using h.tail.start hi

theorem step (h : Advance f C T b x cs ds p r₁ t₁)
    (g : Advance f C T (ε • (b+r₁.sum)) x cs es p r₂ t₂)
    (he : 1 ≤ ε) (n : ℕ) :
    ∃ r t, Advance f C T b x cs (ds++es) p r t ∧ ∀ i ∈ T, x i = 0 →
      (1 ≤ r₁.sum i ∨ 1 ≤ (ε+1)^n * r₂.sum i) → 1 ≤ (ε+1)^(n+1) * r.sum i := by
  have h₀ : 0 ≤ ε := zero_le_one.trans he
  have hm : 0 < ε+1 := by linarith
  let β := (ε+1)⁻¹
  have hb : 0 ≤ β := (inv_pos.mpr hm).le
  have ha : β*ε + β = 1 := by rw [← mul_add_one,inv_mul_cancel₀ hm.ne']
  obtain ⟨t,ht⟩ := mix h g (mul_nonneg hb h₀) hb ha rfl
  refine ⟨_,t,ht,fun i hi hz hf => ?_⟩
  have hx : 1 ≤ (ε+1)^n := one_le_pow₀ (by linarith)
  rw [List.sum_append,sum_scaled,sum_scaled,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc β ε,← mul_add,pow_succ,mul_assoc,
    ← mul_assoc (ε+1) β,mul_inv_cancel₀ hm.ne',one_mul,mul_add]
  rcases hf with h₁|h₂
  · exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hx
      (one_le_mul_of_one_le_of_one_le he h₁))
      (mul_nonneg (zero_le_one.trans hx) (gain g hi hz))
  · exact le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans hx)
      (mul_nonneg h₀ (gain h hi hz))) h₂

theorem next (h : Advance f C T b x cs ds p r t) (he : 1 ≤ r.sum i)
    (hx : ∀ j ∈ T, x j ≤ B) (hk : ∀ j ∈ T \ R, (B : ℝ)+1 ≤ b j) :
    let c := ((B : ℝ)+1) • (b+r.sum)
    (∀ j ∈ T, 0 ≤ c j) ∧ ∀ j ∈ T \ R.erase i, (B : ℝ)+1 ≤ c j := by
  have hB : 0 ≤ (B : ℝ)+1 := by positivity
  refine ⟨fun j hj => mul_nonneg hB (h.supply.finish hj),?_⟩
  intro j hj
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
  change (B : ℝ)+1 ≤ ((B : ℝ)+1) * (b+r.sum) j
  apply le_mul_of_one_le_right hB
  rw [Pi.add_apply]
  by_cases hji : j = i
  · subst j
    exact le_add_of_nonneg_of_le (h.supply.start hj) he
  have hr : j ∈ T \ R := Finset.mem_sdiff.mpr
    ⟨hj,fun h' => hn (Finset.mem_erase.mpr ⟨hji,h'⟩)⟩
  have hl := h.tail.start hj
  rw [Pi.add_apply] at hl
  linarith only [hk j hr,hx j hj,hl]

end Credit
end VASS.Linear.Ledger
