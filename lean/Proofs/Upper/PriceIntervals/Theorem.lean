import Proofs.Upper.PriceIntervals.Split

namespace VASS.Ordinary.Travel.Pricing

open Finset

variable {s r u v : Span} {t a b j n : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {P Q : Finset Span}

namespace Span

open scoped Classical

theorem le_fee (hf : ∀ t ∈ s.times, 0 ≤ f t) (he : s.steady z f)
    (ht : t ∈ s.times) : f t ≤ s.fee z f := by
  obtain ⟨r,hr,hm⟩ := exists_block z ht
  rw [(he.sub hr.2.1).eq hr.2.2.1 hm hr.1.lo_mem]
  exact single_le_sum (f:=fun u => f u.lo)
    (fun u hu => hf _ ((mem_parts.mp hu).2.1.times (mem_parts.mp hu).1.lo_mem))
    (mem_parts.mpr hr)

theorem fee_split (hs : s.good) (hf : ∀ t ∈ s.times, 0 ≤ f t)
    (z q : ℕ → Prop) :
    (∑ r ∈ s.parts z, r.fee q f) ≤ s.fee q f +
      ∑ t ∈ s.links, if z t then f (t+1) else 0 := by
  rw [parts_fee,hs.fee_first,hs.fee_first,add_assoc,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  have hn := hf _ (link_right hi)
  by_cases h₁ : z i <;> by_cases h₂ : q i <;> simp [h₁,h₂,hn]

theorem total_nonneg (hf : ∀ t ∈ s.times, 0 ≤ f t) : 0 ≤ s.total f := sum_nonneg hf

theorem total_mono (hf : ∀ t ∈ s.times, f t ≤ g t) : s.total f ≤ s.total g :=
  sum_le_sum hf

theorem total_inside (hr : r.inside s) (hf : ∀ t ∈ s.times, 0 ≤ f t) :
    r.total f ≤ s.total f :=
  sum_le_sum_of_subset_of_nonneg hr.times (fun t ht _ => hf t ht)

theorem total_split (f : ℕ → ℝ) (h₁ : s.lo ≤ t) (h₂ : t ≤ s.hi) :
    (Span.mk s.lo t).total f + (Span.mk t s.hi).total f = s.total f :=
  sum_Ico_consecutive f h₁ h₂

end Span

theorem price_intervals : PriceIntervals :=
  fun s z => ⟨s.parts_divide z,(s.parts_divide z).total,
    fun f h => h.fee_first z f,fun _ h => h.fee_last⟩

end VASS.Ordinary.Travel.Pricing
