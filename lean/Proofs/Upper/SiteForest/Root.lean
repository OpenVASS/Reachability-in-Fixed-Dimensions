import Statements.SiteForest
import Proofs.Upper.SiteNesting.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v w : Span} {t a b j n h p : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {K : Type} {B : Finset K} {date : K → ℕ}

namespace Layout

@[simp] theorem mem_roots : i ∈ G.roots s U ↔ i ∈ U ∧ s.whole (G.cut i) := mem_filter
@[simp] theorem mem_rest : i ∈ G.rest s U ↔ i ∈ U ∧ ¬ s.whole (G.cut i) := mem_filter

theorem roots_sub (G : Layout O) (s : Span) (U : Finset O) : G.roots s U ⊆ U := filter_subset ..
theorem rest_sub (G : Layout O) (s : Span) (U : Finset O) : G.rest s U ⊆ U := filter_subset ..

theorem pieces_sum (G : Layout O) (s : Span) (U : Finset O) :
    (∑ r ∈ s.parts (G.split U), G.sum r U) = G.sum s U := by
  unfold Layout.sum
  rw [sum_comm]
  exact sum_congr rfl fun i hi => fee_pull _ _ _ _ (fun t _ he => he i hi)

theorem root_sum (G : Layout O) (s : Span) (U : Finset O) :
    G.sum s (G.roots s U) + G.sum s (G.rest s U) = G.sum s U :=
  sum_filter_add_sum_filter_not ..

theorem cell_eq (he : label (G.cut i) t = label (G.cut i) a) :
    G.cell s t i = G.cell s a i := by simp only [cell,he]

theorem self_cell (G : Layout O) (i : O) (ht : t ∈ s.times) : t ∈ G.cell s t i :=
  mem_cell.mpr ⟨ht,rfl⟩

theorem full_cell (ht : t ∈ s.times) (h : s.whole (G.cut i)) :
    G.cell s t i = s.times := by
  ext a
  exact mem_cell.trans ⟨And.left,fun ha => ⟨ha,h.eq ht ha⟩⟩

theorem whole_of_cell (he : G.cell s t i = s.times) : s.whole (G.cut i) := by
  intro a ha
  have hl := (mem_cell.mp (he.symm ▸ link_left ha : a ∈ G.cell s t i)).2
  have hr := (mem_cell.mp (he.symm ▸ link_right ha : a+1 ∈ G.cell s t i)).2
  exact label_edge.mp (hl.symm.trans hr)

theorem Nested.rooted (h : G.Nested s U) (hs : s.good) (hu : U.Nonempty)
    (hw : s.whole (G.split U)) : (G.roots s U).Nonempty := by
  obtain ⟨k,hk,hmax⟩ := exists_max_image U (fun i => (G.cell s s.lo i).card) hu
  have prop (t) (ht : t ∈ s.links) (he : label (G.cut k) s.lo = label (G.cut k) t) :
      ¬G.cut k t := by
    intro hc
    apply hw t ht
    intro i hi
    by_contra h'
    have ha : t+1 ∈ G.cell s t i := mem_cell.mpr ⟨link_right ht,label_edge.mpr h'⟩
    have hn : ¬G.cell s t i ⊆ G.cell s t k :=
      fun e => label_edge.mp (mem_cell.mp (e ha)).2 hc
    have he' := (h t (link_left ht) i hi k hk).resolve_left hn
    have hl := (mem_cell.mp (he' (mem_cell.mpr ⟨hs.lo_mem,he.symm⟩))).2.symm
    have hu' := hmax i hi
    rw [cell_eq he,cell_eq hl] at hu'
    exact hn (eq_of_subset_of_card_le he' hu').ge
  refine ⟨k,mem_roots.mpr ⟨hk,fun a ha => prop a ha ?_⟩⟩
  have aux (t) (ht : t ∈ s.times) : label (G.cut k) s.lo = label (G.cut k) t := by
    induction t, (mem_times.mp ht).1 using Nat.le_induction with
    | base => rfl
    | succ t he ih =>
      have hl : t ∈ s.links := mem_links.mpr ⟨he,(mem_times.mp ht).2⟩
      have hu' := ih (link_left hl)
      exact hu'.trans (label_edge.mpr (prop t hl hu'))
  exact aux a (link_left ha)

theorem Nested.piece_roots (h : G.Nested s U) (r) (hr : r ∈ s.parts (G.split U))
    (hu : U.Nonempty) : (G.roots r U).Nonempty :=
  (h.sub (mem_parts.mp hr).2.1 Subset.rfl).rooted (mem_parts.mp hr).1 hu
    (mem_parts.mp hr).2.2.1

end Layout

end VASS.Ordinary.Travel.Pricing
