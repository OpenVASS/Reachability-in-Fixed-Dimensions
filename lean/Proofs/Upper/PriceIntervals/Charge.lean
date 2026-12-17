import Proofs.Upper.PriceIntervals.Divide

namespace VASS.Ordinary.Travel.Pricing

open Finset

variable {s r u v : Span} {t a b j n : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {P Q : Finset Span}

namespace Span

open scoped Classical

theorem good.head (hs : s.good) (f : ℕ → ℝ) :
    s.total f = f s.lo + ∑ t ∈ s.links, f (t+1) := by
  rw [total,times,links,sum_Ico_add',show s.hi-1+1 = s.hi from hs.end_eq,
    ← sum_Ico_sub_bot f hs]
  ring

theorem good.tail (hs : s.good) (f : ℕ → ℝ) :
    s.total f = f s.last + ∑ t ∈ s.links, f t := by
  rw [total,times,links,← hs.end_eq,sum_Ico_succ_top (mem_times.mp hs.last_mem).1]
  simp [last,add_comm]

theorem good.telescope (hs : s.good) (x y : ℕ → ℝ) :
    s.total (fun t => y t - x t) = y s.last - x s.lo +
      ∑ t ∈ s.links, (y t - x (t+1)) := by
  rw [show s.total (fun t => y t - x t) = s.total y - s.total x from sum_sub_distrib y x,
    hs.head x,hs.tail y,sum_sub_distrib]
  ring

theorem good.cancel (hs : s.good) (x y : ℕ → ℝ) (h : ∀ t ∈ s.links, y t = x (t+1)) :
    s.total (fun t => y t - x t) = y s.last - x s.lo := by
  rw [hs.telescope,sum_eq_zero (fun t ht => sub_eq_zero.mpr (h t ht)),add_zero]

theorem fee_markers (s : Span) (z : ℕ → Prop) (f : ℕ → ℝ) :
    s.fee z f = s.total (fun t => if t = s.lo ∨ z (t-1) then f t else 0) := by
  rw [fee,← (parts_divide s z).total]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hg,hs,hw,hl,_⟩ := mem_parts.mp hr
  rw [total,sum_eq_single_of_mem r.lo hg.lo_mem]
  · rw [if_pos hl]
  intro t ht hs'
  apply if_neg
  have hi := hs.1
  have hm := mem_times.mp ht
  exact fun h => h.elim (by omega) (hw (t-1) (mem_links.mpr (by omega)))

theorem good.fee_first (hs : s.good) (z : ℕ → Prop) (f : ℕ → ℝ) :
    s.fee z f = f s.lo + ∑ t ∈ s.links, if z t then f (t+1) else 0 := by
  rw [fee_markers,hs.head,if_pos (Or.inl rfl)]
  congr 1
  apply sum_congr rfl
  intro t ht
  have h := (mem_links.mp ht).1
  simp [show t+1 ≠ s.lo by omega]

theorem good.fee_last (hs : s.good) (hf : s.steady z f) :
    s.fee z f = f s.last + ∑ t ∈ s.links, if z t then f t else 0 := by
  have hh : (∑ t ∈ s.links, ((if z t then f (t+1) else 0) - (if z t then f t else 0))) =
      ∑ t ∈ s.links, (f (t+1)-f t) := by
    apply sum_congr rfl
    intro t ht
    by_cases he : z t
    · simp [he]
    · simp [he,hf t ht he]
  rw [sum_sub_distrib,sum_sub_distrib] at hh
  rw [hs.fee_first]
  linarith only [hh,hs.head f,hs.tail f]

theorem good.fee_one (hs : s.good) (hz : s.whole z) (f : ℕ → ℝ) :
    s.fee z f = f s.lo := by
  rw [hs.fee_first,sum_eq_zero (fun i hi => if_neg (hz i hi)),add_zero]

theorem fee_nonneg (s : Span) (z : ℕ → Prop) (hf : ∀ t ∈ s.times, 0 ≤ f t) :
    0 ≤ s.fee z f := by
  exact sum_nonneg fun r hr => hf _ ((mem_parts.mp hr).2.1.times (mem_parts.mp hr).1.lo_mem)

end Span

end VASS.Ordinary.Travel.Pricing
