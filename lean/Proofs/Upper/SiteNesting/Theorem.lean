import Proofs.Upper.SiteNesting.Order

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v : Span} {t a b j n h : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}

namespace Layout

noncomputable def boundary (G : Layout O) (U : Finset O) (t : ℕ) :=
  ∑ i ∈ U, if G.cut i t then G.peak i t + G.peak i (t+1) else 0

theorem Regular.boundary_nonneg (h : G.Regular s U) (ht : t ∈ s.links) :
    0 ≤ G.boundary U t := by
  exact Finset.sum_nonneg fun i hi => ite_nonneg
    (add_nonneg (h.nonneg _ hi _ (link_left ht)) (h.nonneg _ hi _ (link_right ht))) le_rfl

theorem Regular.at_boundary (h : G.Regular s U) (ht : t ∈ s.links) (hi : i ∈ U)
    (hc : G.cut i t) : G.peak i t + G.peak i (t+1) ≤ G.boundary U t := by
  unfold boundary
  have he := single_le_sum (s:=U) (f:=fun i => if G.cut i t then
    G.peak i t + G.peak i (t+1) else 0) (fun j hj => ite_nonneg
      (add_nonneg (h.nonneg j hj _ (link_left ht)) (h.nonneg j hj _ (link_right ht))) le_rfl) hi
  simpa only [if_pos hc] using he

theorem Regular.boundary_sum (h : G.Regular s U) (hs : s.good) :
    (∑ t ∈ s.links, G.boundary U t) ≤ 2 * G.sum s U := by
  unfold boundary Layout.sum
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  have he := hs.fee_first (G.cut i) (G.peak i)
  have hh := hs.fee_last (h.steady i hi)
  simp only [ite_add_zero, sum_add_distrib]
  linarith only [he,hh,h.nonneg _ hi _ hs.lo_mem,h.nonneg _ hi _ hs.last_mem]

theorem Regular.increase (h : G.Regular s U) (ht : t ∈ s.links) (i : O) :
    (if (G.nest U).cut i t then G.peak i (t+1) else 0) ≤
      (if G.cut i t then G.peak i (t+1) else 0) + G.boundary U t := by
  by_cases he : G.cut i t
  · rw [if_pos he,if_pos (show (G.nest U).cut i t from Or.inl he)]
    exact le_add_of_nonneg_right (h.boundary_nonneg ht)
  rw [if_neg he,zero_add]
  split
  · next hc =>
    obtain ⟨j,hj,hj',h₁⟩ := hc.resolve_left he
    refine le_trans ?_ (h.at_boundary ht hj hj')
    exact h₁.elim (fun e => e.trans (le_add_of_nonneg_right (h.nonneg _ hj _ (link_right ht))))
      (fun e => e.trans (le_add_of_nonneg_left (h.nonneg _ hj _ (link_left ht))))
  · exact h.boundary_nonneg ht

theorem Regular.nest_sum (h : G.Regular s U) (hs : s.good) :
    (G.nest U).sum s U ≤ (1+2*U.card:ℝ) * G.sum s U := by
  calc
    _ ≤ ∑ i ∈ U, (s.fee (G.cut i) (G.peak i) + 2 * G.sum s U) := by
      apply sum_le_sum
      intro i _
      rw [hs.fee_first,hs.fee_first,add_assoc]
      refine add_le_add le_rfl ((sum_le_sum (fun t ht => h.increase ht i)).trans ?_)
      rw [sum_add_distrib]
      exact add_le_add le_rfl (h.boundary_sum hs)
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      change G.sum s U + _ = _
      ring

end Layout

theorem site_nesting : SiteNesting := by
  intro O s U G hs h
  exact ⟨h.nest_regular,G.nest_refines s U,rfl,h.nest_ordered,h.nest_ordered.nested,h.nest_sum hs⟩

end VASS.Ordinary.Travel.Pricing
