import Proofs.Upper.SiteVariation.Floor

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v : Span} {t a b j n h : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {p : O → ℕ → ℝ} {D R : ℝ}

namespace Span

theorem good.delta (hs : s.good) (g : ℕ → ℝ) :
    (∑ t ∈ s.links, (g (t+1) - g t)) = g s.last - g s.lo := by
  rw [sum_sub_distrib]
  linarith only [hs.head g,hs.tail g]

theorem good.jump_sum (hs : s.good) (hd : 0 < D)
    (he : ∀ t ∈ s.links, f t ≤ f (t+1)) (hr : f s.last - f s.lo ≤ R) :
    (∑ t ∈ s.links, if jump f D t then (1:ℝ) else 0) ≤ 1 + R / D := by
  refine (sum_le_sum (fun t ht => floor_step hd (he t ht))).trans ?_
  rw [hs.delta (fun t => (⌊f t/D⌋:ℝ))]
  have hq := div_le_div_of_nonneg_right hr hd.le
  rw [sub_div] at hq
  linarith only [Int.floor_le (f s.last / D), Int.lt_floor_add_one (f s.lo / D), hq]

theorem good.jump_fee (hs : s.good) (hd : 0 < D)
    (he : s.rising z f) (hr : s.calm z f R) (hw : s.whole z)
    (hg : s.steady z g) (hn : 0 ≤ g s.lo) :
    s.fee (tighten z f D) g ≤ (2 + R/D)*g s.lo := by
  have hu := hs.jump_sum hd (fun t ht => he t ht (hw _ ht))
    (hr _ hs.last_mem _ hs.lo_mem (hw.eq hs.last_mem hs.lo_mem))
  have hb := mul_le_mul_of_nonneg_right hu hn
  rw [hs.fee_first]
  calc
    _ = g s.lo + (∑ t ∈ s.links, if jump f D t then (1:ℝ) else 0)*g s.lo := by
      rw [sum_mul]
      congr 1
      apply sum_congr rfl
      intro i hi
      by_cases h : jump f D i <;>
        simp [tighten,h,hw i hi,hg.eq hw (link_right hi) hs.lo_mem]
    _ ≤ _ := by linarith only [hb]

theorem tighten_fee (hd : 0 < D) (he : s.rising z f) (hr : s.calm z f R)
    (hg : s.steady z g) (hn : ∀ t ∈ s.times, 0 ≤ g t) :
    s.fee (tighten z f D) g ≤ (2 + R/D)*s.fee z g := by
  rw [← fee_pull s z (tighten z f D) g (fun _ _ => Or.inl)]
  conv_rhs => rw [fee,mul_sum]
  apply sum_le_sum
  intro r h
  obtain ⟨hs,hu,hw,_⟩ := mem_parts.mp h
  exact hs.jump_fee hd (he.sub hu) (hr.sub hu) hw (hg.sub hu) (hn _ (hu.times hs.lo_mem))

end Span

end VASS.Ordinary.Travel.Pricing
