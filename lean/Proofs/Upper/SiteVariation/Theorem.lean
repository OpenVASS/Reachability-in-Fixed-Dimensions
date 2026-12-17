import Proofs.Upper.SiteVariation.Grid

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v : Span} {t a b j n h : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}
  {p : O → ℕ → ℝ} {D R : ℝ}

namespace Layout

theorem calm.sub (h : G.calm s U p R) (hs : r.inside s) (hu : V ⊆ U) :
    G.calm r V p R := fun i hi => (h i (hu hi)).sub hs

theorem calm.refines (h : G.calm s U p R) (he : H.Refines G s U) : H.calm s U p R :=
  fun i hi a ha t ht hl => h i hi a ha t ht (mem_cell.mp
    (he.cells hi ha (mem_cell.mpr ⟨ht,hl⟩))).2

theorem Refines.trans {J : Layout O} (he : H.Refines G s U) (hj : G.Refines J s U) :
    H.Refines J s U := fun _ hi _ ht h => he _ hi _ ht (hj _ hi _ ht h)

theorem Refines.refl (G : Layout O) (s : Span) (U : Finset O) : G.Refines G s U :=
  fun _ _ _ _ => id

def grid (G : Layout O) (p : O → ℕ → ℝ) (D : ℝ) : Layout O :=
  {G with cut := fun i => tighten (G.cut i) (p i) D}

end Layout

theorem site_variation : SiteVariation := by
  intro O s U G p D R h hr hc hd
  refine ⟨G.grid p D,fun _ _ _ _ => Or.inl,rfl,?_,fun _ _ => tightened _ _ _ hd,?_⟩
  · exact ⟨fun _ hi t ht he => h.steady _ hi t ht (fun e => he (.inl e)),h.nonneg⟩
  · rw [Layout.sum,Layout.sum,mul_sum]
    exact sum_le_sum fun i hi => tighten_fee hd (hr i hi) (hc i hi) (h.steady i hi) (h.nonneg i hi)

end VASS.Ordinary.Travel.Pricing
