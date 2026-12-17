import Statements.SiteNesting
import Proofs.Upper.PriceIntervals.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v : Span} {t a b j n h : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}

namespace Layout

@[simp] theorem mem_cell : a ∈ G.cell s t i ↔ a ∈ s.times ∧ label (G.cut i) t = label (G.cut i) a :=
  mem_filter

theorem cell_sub (hr : r.inside s) (G : Layout O) (t) (i) : G.cell r t i ⊆ G.cell s t i :=
  fun _ ha => mem_cell.mpr ⟨hr.times (mem_cell.mp ha).1,(mem_cell.mp ha).2⟩

theorem sub_cell (hr : r.inside s) (he : G.cell s t i ⊆ G.cell s t k) :
    G.cell r t i ⊆ G.cell r t k := fun _ ha =>
  mem_cell.mpr ⟨(mem_cell.mp ha).1,(mem_cell.mp (he (cell_sub hr _ _ _ ha))).2⟩

theorem Regular.sub (h : G.Regular s U) (hr : r.inside s) (hv : V ⊆ U) : G.Regular r V :=
  ⟨fun _ hi => (h.steady _ (hv hi)).sub hr,
    fun _ hi _ ht => h.nonneg _ (hv hi) _ (hr.times ht)⟩

theorem Nested.sub (h : G.Nested s U) (hr : r.inside s) (hv : V ⊆ U) : G.Nested r V :=
  fun t ht i hi k hk => (h t (hr.times ht) i (hv hi) k (hv hk)).imp (sub_cell hr) (sub_cell hr)

theorem Ordered.sub (h : G.Ordered s U) (hr : r.inside s) (hv : V ⊆ U) : G.Ordered r V :=
  fun t ht i hi k hk hm => sub_cell hr (h t (hr.times ht) i (hv hi) k (hv hk) hm)

theorem Ordered.nested (h : G.Ordered s U) : G.Nested s U := by
  intro t ht i hi k hk
  exact (le_total (G.peak i t) (G.peak k t)).imp (h _ ht i hi k hk) (h _ ht k hk i hi)

theorem depth_card (G : Layout O) (s : Span) (U : Finset O) : G.Depth s U U.card :=
  fun _ _ => card_image_le

theorem Depth.sub (hh : G.Depth s U h) (hr : r.inside s) (hv : V ⊆ U) :
    G.Depth r V h := by
  intro t ht
  have he : V.image (G.cell r t) ⊆ (U.image (G.cell s t)).image (· ∩ r.times) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨_,mem_image_of_mem _ (hv hi),?_⟩
    ext a
    simp only [mem_inter,mem_cell]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hr.times h.1,h.2⟩,h.1⟩⟩
  exact (card_le_card he).trans (card_image_le.trans (hh _ (hr.times ht)))

theorem Refines.sub (he : H.Refines G s U) (hr : r.inside s) (hv : V ⊆ U) :
    H.Refines G r V := fun _ hi _ ht => he _ (hv hi) _ (hr.links ht)

theorem Refines.whole (he : H.Refines G s U) (hi : i ∈ U) (hz : s.whole (H.cut i)) :
    s.whole (G.cut i) := fun t ht h => hz _ ht (he _ hi t ht h)

theorem Refines.cells (he : H.Refines G s U) (hi : i ∈ U) (ht : t ∈ s.times) :
    H.cell s t i ⊆ G.cell s t i := by
  intro a ha
  obtain ⟨r,hr,ht'⟩ := exists_block (H.cut i) ht
  have hu := (hr.fiber ht' (mem_cell.mp ha).1).mpr (mem_cell.mp ha).2.symm
  have hw := (he.sub hr.2.1 Subset.rfl).whole hi hr.2.2.1
  exact mem_cell.mpr ⟨(mem_cell.mp ha).1,hw.eq ht' hu⟩

theorem Regular.sum_nonneg (h : G.Regular s U) : 0 ≤ G.sum s U :=
  Finset.sum_nonneg fun i hi => fee_nonneg _ _ (h.nonneg i hi)

theorem Regular.sum_le (h : G.Regular s U) (hr : r.inside s) (hv : V ⊆ U) :
    G.sum r V ≤ G.sum s U := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hv
    (fun i hi _ => fee_nonneg s (G.cut i) (h.nonneg i hi)))
  exact sum_le_sum fun i hi => fee_inside hr (h.nonneg i (hv hi)) (h.steady i (hv hi))

theorem Regular.le_sum (h : G.Regular s U) (hi : i ∈ U) (ht : t ∈ s.times) :
    G.peak i t ≤ G.sum s U :=
  (le_fee (h.nonneg _ hi) (h.steady _ hi) ht).trans
    (single_le_sum (f:=fun i => s.fee (G.cut i) (G.peak i))
      (fun i hu => fee_nonneg s (G.cut i) (h.nonneg i hu)) hi)

end Layout

end VASS.Ordinary.Travel.Pricing
