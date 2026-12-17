import Proofs.Upper.SiteNesting.Cells

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

variable {s r u v : Span} {t a b j n h : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {O : Type} {U V P : Finset O} {G H : Layout O} {i k : O}

namespace Layout

theorem nest_refines (G : Layout O) (s : Span) (U : Finset O) :
    (G.nest U).Refines G s U := fun _ _ _ _ => Or.inl

theorem Regular.nest_regular (h : G.Regular s U) : (G.nest U).Regular s U :=
  ⟨fun _ hi t ht e => h.steady _ hi t ht (fun a => e (.inl a)),h.nonneg⟩

theorem Regular.inherit (h : G.Regular s U) (hi : i ∈ U) (hk : k ∈ U)
    (ht : t ∈ s.links) (hu : ¬ (G.nest U).cut i t)
    (hp : G.peak i t ≤ G.peak k t ∨ G.peak i (t+1) ≤ G.peak k (t+1)) :
    ¬ (G.nest U).cut k t := by
  have he := h.steady i hi t ht (fun a => hu (.inl a))
  rw [he] at hp
  have hc : ¬G.cut k t := fun c => hu (.inr ⟨k,hk,c,hp⟩)
  rw [h.steady k hk t ht hc,or_self] at hp
  rintro (h'|⟨j,hj,hc',h₁|h₂⟩)
  · exact hc h'
  · exact hu (.inr ⟨j,hj,hc',Or.inl (hp.trans h₁)⟩)
  · exact hu (.inr ⟨j,hj,hc',Or.inr (hp.trans h₂)⟩)

theorem Regular.nest_ordered (h : G.Regular s U) : (G.nest U).Ordered s U := by
  intro t ht i hi k hk hp a ha
  let H := G.nest U
  obtain ⟨r,hr,ht'⟩ := exists_block (H.cut i) ht
  have hu := (hr.fiber ht' (mem_cell.mp ha).1).mpr (mem_cell.mp ha).2.symm
  let P (u) := G.peak i u ≤ G.peak k u
  have edge (u) (he : u ∈ r.links) : P u ↔ P (u+1) := by
    have hs := hr.2.1.links he
    have hi' := hr.2.2.1 u he
    have eq : P u ∨ P (u+1) → (P u ↔ P (u+1)) := by
      intro he'
      have hk' := h.inherit hi hk hs hi' he'
      unfold P
      rw [h.steady i hi u hs (fun a => hi' (.inl a)),
        h.steady k hk u hs (fun a => hk' (.inl a))]
    exact ⟨fun e => (eq (.inl e)).mp e,fun e => (eq (.inr e)).mpr e⟩
  have eq (u) (he : u ∈ r.times) : P r.lo ↔ P u :=
    along (R:=fun a b => P a ↔ P b) hr.1.lo_mem he (mem_times.mp he).1
      (fun _ => Iff.rfl) (fun _ _ _ => Iff.trans) (fun t ht _ _ => edge t ht)
  have whole : r.whole (H.cut k) := fun u he =>
    h.inherit hi hk (hr.2.1.links he) (hr.2.2.1 u he)
      (.inl ((eq u (link_left he)).mp ((eq t ht').mpr hp)))
  exact mem_cell.mpr ⟨(mem_cell.mp ha).1,whole.eq ht' hu⟩

end Layout

end VASS.Ordinary.Travel.Pricing
