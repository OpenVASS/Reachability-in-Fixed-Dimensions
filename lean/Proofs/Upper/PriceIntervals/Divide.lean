import Proofs.Upper.PriceIntervals.Label

namespace VASS.Ordinary.Travel.Pricing

open Finset

variable {s r u v : Span} {t a b j n : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {P Q : Finset Span}

namespace Span

open scoped Classical

theorem exists_block (z : ℕ → Prop) (ht : t ∈ s.times) : ∃ r, s.block z r ∧ t ∈ r.times := by
  let U := s.times.filter fun i => label z i = label z t
  have hm : t ∈ U := mem_filter.mpr ⟨ht,rfl⟩
  have hn : U.Nonempty := ⟨t,hm⟩
  let a := U.min' hn
  let b := U.max' hn
  have ha : a ∈ s.times ∧ label z a = label z t := mem_filter.mp (min'_mem _ _)
  have hb : b ∈ s.times ∧ label z b = label z t := mem_filter.mp (max'_mem _ _)
  have hl : a ≤ t := min'_le _ _ hm
  have hr : t ≤ b := le_max' _ _ hm
  have ha' := mem_times.mp ha.1
  have hb' := mem_times.mp hb.1
  let r : Span := ⟨a,b+1⟩
  have h₀ : r.good := Nat.lt_succ_of_le (hl.trans hr)
  refine ⟨r,⟨h₀,⟨ha'.1,hb'.2⟩,whole_of_label (ha.2.trans hb.2.symm),?_,?_⟩,
    mem_times.mpr ⟨hl,Nat.lt_succ_of_le hr⟩⟩
  · change a = _ ∨ z (a-1)
    by_contra! h
    have he := label_edge.mpr h.2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at he
    have : a ≤ a-1 := min'_le U _ (mem_filter.mpr
      ⟨mem_times.mpr ⟨by omega,by omega⟩,he.trans ha.2⟩)
    omega
  · change b+1 = _ ∨ z b
    by_contra! h
    have he := label_edge.mpr h.2
    have : b+1 ≤ b := le_max' U _ (mem_filter.mpr
      ⟨mem_times.mpr ⟨by omega,by omega⟩,he.symm.trans hb.2⟩)
    omega

theorem inside.antisymm (h : r.inside s) (h' : s.inside r) : r = s :=
  Span.ext (le_antisymm h'.1 h.1) (le_antisymm h.2 h'.2)

theorem block.contains (h : s.block z r) (ha : a ∈ r.times) (hu : u.inside s)
    (hz : u.whole z) (hu' : a ∈ u.times) : u.inside r := by
  have he : u.times ⊆ r.times := fun i hi =>
    (h.fiber ha (hu.times hi)).mpr (hz.eq hi hu')
  exact inside_of_ends (he (mem_good hu').lo_mem) (he (mem_good hu').last_mem)

theorem block.unique (h : s.block z r) (h' : s.block z u)
    (ha : a ∈ r.times) (ha' : a ∈ u.times) : u = r :=
  (h.contains ha h'.2.1 h'.2.2.1 ha').antisymm (h'.contains ha' h.2.1 h.2.2.1 ha)

theorem parts_divide (s : Span) (z : ℕ → Prop) : s.divides (s.parts z) := by
  refine ⟨fun _ h => ⟨(mem_parts.mp h).1,(mem_parts.mp h).2.1⟩,fun t ht => ?_⟩
  obtain ⟨r,hr,ht⟩ := exists_block z ht
  exact ⟨r,⟨mem_parts.mpr hr,ht⟩,fun _ h => hr.unique (mem_parts.mp h.1) ht h.2⟩

theorem divides.sum (hd : s.divides P) {α : Type} [AddCommMonoid α] (f : ℕ → α) :
    (∑ r ∈ P, ∑ t ∈ r.times, f t) = ∑ t ∈ s.times, f t := by
  have he : P.biUnion times = s.times := by
    ext t
    rw [mem_biUnion]
    exact ⟨fun ⟨r,hr,ht⟩ => (hd.1 r hr).2.times ht,fun ht => (hd.2 t ht).exists⟩
  rw [← he,sum_biUnion]
  refine fun r hr u hu hne => disjoint_left.mpr ?_
  intro t ht ht'
  exact hne ((hd.2 t ((hd.1 r hr).2.times ht)).unique ⟨hr,ht⟩ ⟨hu,ht'⟩)

theorem divides.total (hd : s.divides P) (f : ℕ → ℝ) :
    (∑ r ∈ P, r.total f) = s.total f := hd.sum f

end Span

end VASS.Ordinary.Travel.Pricing
