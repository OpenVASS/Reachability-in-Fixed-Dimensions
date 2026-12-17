import Statements.InteriorBudget
import Proofs.Upper.RootRemoval.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {R₀ : ℕ → Finset O} {T : ℝ}
    {g : ℕ → Prop} {f : ℕ → ℝ} {Q : Finset Span}

namespace Span

theorem divides.links_sum (hd : s.divides Q) (hf : ∀ t ∈ s.links, 0 ≤ f t) :
    (∑ r ∈ Q, ∑ t ∈ r.links, f t) ≤ ∑ t ∈ s.links, f t := by
  have he : Q.biUnion links ⊆ s.links := by
    intro t ht
    obtain ⟨r,hr,ht⟩ := mem_biUnion.mp ht
    exact (hd.1 r hr).2.links ht
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun t ht _ => hf t ht))
  rw [sum_biUnion]
  refine fun r hr u hu hne => disjoint_left.mpr ?_
  intro t ht ht'
  exact hne ((hd.2 t ((hd.1 r hr).2.times (link_left ht))).unique
    ⟨hr,link_left ht⟩ ⟨hu,link_left ht'⟩)

theorem boundary_nonneg (hf : ∀ t ∈ s.times, 0 ≤ f t) (g : ℕ → Prop)
    (ht : t ∈ s.links) : 0 ≤ if g t then f t + f (t+1) else 0 :=
  ite_nonneg (add_nonneg (hf _ (link_left ht)) (hf _ (link_right ht))) le_rfl

theorem boundaries_nonneg (hf : ∀ t ∈ s.times, 0 ≤ f t) (g : ℕ → Prop) :
    0 ≤ s.boundaries g f := sum_nonneg fun _ ht => boundary_nonneg hf g ht

theorem boundaries_mono (hr : r.inside s) (hf : ∀ t ∈ s.times, 0 ≤ f t) (g : ℕ → Prop) :
    r.boundaries g f ≤ s.boundaries g f :=
  sum_le_sum_of_subset_of_nonneg hr.links (fun _ ht _ => boundary_nonneg hf g ht)

theorem boundaries_eq (s : Span) (g : ℕ → Prop) (f : ℕ → ℝ) :
    s.boundaries g f = (∑ t ∈ s.links, if g t then f t else 0) +
      ∑ t ∈ s.links, if g t then f (t+1) else 0 := by
  rw [boundaries,← sum_add_distrib]
  exact sum_congr rfl fun t _ => by split <;> simp

theorem good.boundaries_le (hs : s.good) (hf : ∀ t ∈ s.times, 0 ≤ f t) (he : s.steady g f) :
    s.boundaries g f ≤ 2 * s.fee g f := by
  rw [boundaries_eq]
  linarith only [hs.fee_last he,hs.fee_first g f,hf _ hs.lo_mem,hf _ hs.last_mem]

theorem good.fee_le (hs : s.good) (hf : ∀ t ∈ s.times, 0 ≤ f t) (he : s.steady g f)
    (hw : ¬ s.whole g) : s.fee g f ≤ s.boundaries g f := by
  have hn : (s.links.filter g).Nonempty := by
    unfold whole at hw
    push Not at hw
    exact ⟨hw.choose,mem_filter.mpr hw.choose_spec⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image _ id hn
  obtain ⟨ha,hg⟩ := mem_filter.mp ha
  have h : f s.lo = f a :=
    along (R:=fun a b => f a = f b) hs.lo_mem (link_left ha) (mem_links.mp ha).1
      (fun _ => rfl) (fun _ _ _ => Eq.trans)
      (fun t ht _ hlt => he t ht (fun h => hlt.not_ge (hm _ (mem_filter.mpr ⟨ht,h⟩))))
  rw [hs.fee_first,boundaries_eq,h]
  refine add_le_add ?_ le_rfl
  exact le_trans (if_pos hg).symm.le
    (single_le_sum (f:=fun t => if g t then f t else 0)
      (fun _ ht => ite_nonneg (hf _ (link_left ht)) le_rfl) ha)

end Span

end VASS.Ordinary.Travel.Pricing
