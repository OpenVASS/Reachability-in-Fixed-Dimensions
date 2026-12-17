import Proofs.Upper.SiteForest.Root

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v w : Span} {t a b j n h p : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {K : Type} {B : Finset K} {date : K → ℕ}

namespace Layout

theorem Depth.rest (hd : G.Depth s U (h+1)) (hr : (G.roots s U).Nonempty) :
    G.Depth s (G.rest s U) h := by
  intro t ht
  have hs : (G.rest s U).image (G.cell s t) ⊂ U.image (G.cell s t) := by
    refine ⟨image_mono _ (G.rest_sub s U),fun he => ?_⟩
    obtain ⟨i,hi⟩ := hr
    obtain ⟨j,hj,hij⟩ := mem_image.mp (he (mem_image_of_mem _ (mem_roots.mp hi).1))
    exact (mem_rest.mp hj).2 (whole_of_cell (hij.trans (full_cell ht (mem_roots.mp hi).2)))
  exact Nat.le_of_lt_succ ((card_lt_card hs).trans_le (hd t ht))

theorem Depth.child (hd : G.Depth s U (h+1)) (hn : G.Nested s U)
    (hp : (G.roots s U).Nonempty) (hu : (G.rest s U).Nonempty)
    (r) (hr : r ∈ s.parts (G.split (G.rest s U))) : G.Depth r U h := by
  have hs := (mem_parts.mp hr).2.1
  have hm := (hd.rest hp).sub hs Subset.rfl
  obtain ⟨j,hj⟩ := (hn.sub (inside.refl s) (G.rest_sub s U)).piece_roots r hr hu
  intro t ht
  refine le_trans (card_le_card ?_) (hm t ht)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  by_cases hw : s.whole (G.cut i)
  · exact mem_image.mpr ⟨j,(mem_roots.mp hj).1,(full_cell ht (mem_roots.mp hj).2).trans
      (full_cell ht (hw.sub hs)).symm⟩
  · exact mem_image_of_mem _ (mem_rest.mpr ⟨hi,hw⟩)

theorem Depth.pos (hd : G.Depth s U h) (hs : s.good) (hu : U.Nonempty) : 0 < h :=
  lt_of_lt_of_le (card_pos.mpr (hu.image _)) (hd _ hs.lo_mem)

theorem label_split_eq (hi : i ∈ U) (he : label (G.cut i) a = label (G.cut i) b) :
    label (G.split U) a = label (G.split U) b := by
  rcases le_total a b with h|h
  · exact label_eq_of (fun _ hl hr hs => of_label_eq he hl hr (hs _ hi)) h
  · exact (label_eq_of (fun _ hl hr hs => of_label_eq he.symm hl hr (hs _ hi)) h).symm

theorem cell_inside (h : s.block (G.split U) r) (hi : i ∈ U) (ht : t ∈ r.times) :
    G.cell s t i = G.cell r t i := by
  refine le_antisymm ?_ (cell_sub h.2.1 _ _ _)
  intro a ha
  have he := (mem_cell.mp ha).2
  exact mem_cell.mpr ⟨(h.fiber ht (mem_cell.mp ha).1).mpr (label_split_eq hi he.symm),he⟩

end Layout

end VASS.Ordinary.Travel.Pricing
