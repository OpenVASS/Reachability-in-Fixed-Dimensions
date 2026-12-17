import Proofs.Upper.PriceIntervals.Span

namespace VASS.Ordinary.Travel.Pricing

open Finset

variable {s r u v : Span} {t a b j n : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {P Q : Finset Span}

namespace Span

open scoped Classical

theorem label_succ (z : ℕ → Prop) (t : ℕ) :
    label z (t+1) = label z t + if z t then 1 else 0 := by
  rw [label,label,range_add_one]
  by_cases h : z t <;> simp [filter_insert,h]

theorem label_mono (z : ℕ → Prop) : Monotone (label z) :=
  monotone_nat_of_le_succ fun t => by rw [label_succ];omega

theorem label_edge : label z t = label z (t+1) ↔ ¬z t := by
  rw [label_succ]
  by_cases h : z t <;> simp [h]

theorem of_label_eq (h : label z a = label z b) (ht : a ≤ t) (ht' : t < b) : ¬z t :=
  label_edge.mp ((label_mono z (Nat.le_succ t)).antisymm
    (((label_mono z ht').trans_eq h.symm).trans (label_mono z ht)))

theorem label_eq_of (h : ∀ i, a ≤ i → i < b → ¬z i) (hle : a ≤ b) :
    label z a = label z b := by
  induction b,hle using Nat.le_induction with
  | base => rfl
  | succ b he ih =>
    exact (ih (fun i hi hi' => h i hi (by omega))).trans
      (label_edge.mpr (h b he (by omega)))

theorem whole.eq (h : s.whole z) (ha : a ∈ s.times) (hb : b ∈ s.times) :
    label z a = label z b := by
  have eq (t) (ht : t ∈ s.times) : label z s.lo = label z t :=
    label_eq_of (fun i hi hi' => h i (mem_links.mpr ⟨hi,
      lt_of_le_of_lt hi' (mem_times.mp ht).2⟩)) (mem_times.mp ht).1
  exact (eq a ha).symm.trans (eq b hb)

theorem whole_of_label (h : label z s.lo = label z s.last) : s.whole z := by
  intro t ht
  obtain ⟨hl,hr⟩ := mem_links.mp ht
  exact of_label_eq h hl (by unfold last;omega)

@[simp] theorem mem_parts : r ∈ s.parts z ↔ s.block z r := by
  unfold parts
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  obtain ⟨hg,hs,_⟩ := h
  exact mem_image.mpr ⟨(r.lo,r.last),mem_product.mpr
    ⟨hs.times hg.lo_mem,hs.times hg.last_mem⟩,by simp [hg.end_eq]⟩

theorem block.left (h : s.block z r) (ht : t ∈ s.times) (he : label z t = label z r.lo) :
    r.lo ≤ t := by
  obtain ⟨_,_,_,h₁|h₁,_⟩ := h
  · exact h₁.symm ▸ (mem_times.mp ht).1
  · by_contra! hlt
    exact of_label_eq he (by omega) (by omega) h₁

theorem block.right (h : s.block z r) (ht : t ∈ s.times) (he : label z r.last = label z t) :
    t < r.hi := by
  obtain ⟨hg,_,_,_,h₁|h₁⟩ := h
  · exact h₁.symm ▸ (mem_times.mp ht).2
  · by_contra! hle
    exact of_label_eq he le_rfl (by unfold last;unfold good at hg;omega) h₁

theorem block.fiber (h : s.block z r) (ha : a ∈ r.times) (ht : t ∈ s.times) :
    t ∈ r.times ↔ label z t = label z a := by
  refine ⟨fun hu => h.2.2.1.eq hu ha,fun he => mem_times.mpr ⟨h.left ht
    (he.trans (h.2.2.1.eq ha h.1.lo_mem)),h.right ht ?_⟩⟩
  exact (h.2.2.1.eq h.1.last_mem ha).trans he.symm

end Span

end VASS.Ordinary.Travel.Pricing
