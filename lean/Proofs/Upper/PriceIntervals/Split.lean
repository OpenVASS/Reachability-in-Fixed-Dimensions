import Proofs.Upper.PriceIntervals.Charge

namespace VASS.Ordinary.Travel.Pricing

open Finset

variable {s r u v : Span} {t a b j n : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {P Q : Finset Span}

namespace Span

open scoped Classical

theorem block.starts (h : s.block z r) (ht : t ∈ r.times) :
    t = r.lo ↔ t = s.lo ∨ z (t-1) := by
  refine ⟨fun he => he.symm ▸ h.2.2.2.1,fun he => ?_⟩
  by_contra h'
  have hi := h.2.1.1
  have hm := mem_times.mp ht
  exact he.elim (by omega) (h.2.2.1 (t-1) (mem_links.mpr (by omega)))

theorem parts_fee (s : Span) (z q : ℕ → Prop) (f : ℕ → ℝ) :
    (∑ r ∈ s.parts z, r.fee q f) = s.fee (fun t => z t ∨ q t) f := by
  rw [fee_markers s,← (parts_divide s z).total]
  apply sum_congr rfl
  intro r hr
  rw [fee_markers]
  apply sum_congr rfl
  intro t ht
  dsimp only
  simp only [(mem_parts.mp hr).starts ht,or_assoc]
  split_ifs <;> rfl

theorem fee_pull (s : Span) (z q : ℕ → Prop) (f : ℕ → ℝ)
    (h : ∀ t ∈ s.links, z t → q t) :
    (∑ r ∈ s.parts z, r.fee q f) = s.fee q f := by
  rw [parts_fee]
  by_cases hs : s.good
  · rw [hs.fee_first,hs.fee_first]
    congr 1
    exact sum_congr rfl fun t ht => by simp [or_iff_right_of_imp (h t ht)]
  · have he : s.times = ∅ := Ico_eq_empty_of_le (not_lt.mp hs)
    simp [parts,he,fee]

theorem fee_compare (hs : r.inside s) (hf : ∀ t ∈ s.times, 0 ≤ f t)
    (hf' : s.steady z f) (hq : ∀ t ∈ r.links, q t → z t)
    (hg : ∀ t ∈ r.times, g t ≤ f t) : r.fee q g ≤ s.fee z f := by
  have hex (u) (hu : u ∈ r.parts q) : ∃ v, v ∈ s.parts z ∧ u.lo ∈ v.times := by
    exact ((parts_divide s z).2 _ (hs.times ((mem_parts.mp hu).2.1.times
      (mem_parts.mp hu).1.lo_mem))).exists
  choose! e he hm using hex
  have inj : Set.InjOn e (r.parts q) := by
    intro u hu v hv eq
    have hc := (mem_parts.mp (he u hu)).2.2.1.eq (hm u hu) (eq.symm ▸ hm v hv)
    have h₁ := mem_parts.mp hu
    have h₂ := mem_parts.mp hv
    have h₃ := h₁.2.1.times h₁.1.lo_mem
    have h₄ := h₂.2.1.times h₂.1.lo_mem
    have sub (t) (hl : u.lo ≤ t) (hr : t < v.lo) : ¬q t :=
      fun ht => of_label_eq hc hl hr (hq _ (mem_links.mpr
        ⟨(mem_times.mp h₃).1.trans hl,lt_of_le_of_lt hr (mem_times.mp h₄).2⟩) ht)
    have hh : label q u.lo = label q v.lo := by
      rcases le_total u.lo v.lo with h|h
      · exact label_eq_of sub h
      · exact (label_eq_of (fun t hl hr ht => of_label_eq hc.symm hl hr (hq _
          (mem_links.mpr ⟨(mem_times.mp h₄).1.trans hl,
            lt_of_le_of_lt hr (mem_times.mp h₃).2⟩) ht)) h).symm
    exact h₂.unique h₁ ((h₂.fiber h₂.1.lo_mem h₃).mpr hh) h₁.1.lo_mem
  rw [fee,fee]
  calc
    _ ≤ ∑ v ∈ (r.parts q).image e, f v.lo := by
      rw [sum_image inj]
      refine sum_le_sum fun u hu => (hg _ ((mem_parts.mp hu).2.1.times
        (mem_parts.mp hu).1.lo_mem)).trans_eq ?_
      have h := mem_parts.mp (he u hu)
      exact (hf'.sub h.2.1).eq h.2.2.1 (hm u hu) h.1.lo_mem
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr he)
      (fun v hv _ => hf _ ((mem_parts.mp hv).2.1.times (mem_parts.mp hv).1.lo_mem))

theorem fee_inside (hs : r.inside s) (hf : ∀ t ∈ s.times, 0 ≤ f t)
    (hf' : s.steady z f) : r.fee z f ≤ s.fee z f :=
  fee_compare hs hf hf' (fun _ _ => id) (fun _ _ => le_rfl)

end Span

end VASS.Ordinary.Travel.Pricing
