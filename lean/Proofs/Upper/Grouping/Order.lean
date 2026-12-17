import Proofs.Upper.Grouping.Scale

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g b : Price d} {x y : Stock d}

variable {s : ℕ} {C : Finset (Stock d)} {Z : Fin s → Set (Stock d)}
    {r : Fin s → Price d} {i j k : Fin s} {S : Finset (Fin s)}

theorem signs (H : Space d) (f : Price d) : Mixed H f ∨ Above H f ∨ Below H f := by
  by_cases ha : Above H f
  · exact .inr (.inl ha)
  by_cases hb : Below H f
  · exact .inr (.inr hb)
  unfold Above at ha;unfold Below at hb
  push Not at ha hb
  exact .inl ⟨ha,hb⟩

theorem mixed_scale (hm : Mixed H f) {t : ℝ} (hs : Scale H f g t)
    (ho : Increasing H f g ∨ Increasing H g f) : t = 1 := by
  obtain ⟨⟨x,hx,he⟩,y,hy,ht⟩ := hm
  rcases ho with h | h
  · have hx' := h x hx
    have hy' := h y hy
    rw [hs x hx.1] at hx'
    rw [hs y hy.1] at hy'
    apply le_antisymm
    · exact (mul_le_mul_iff_left₀ (neg_pos.mpr he)).mp (by simpa using hx')
    · exact (mul_le_mul_iff_left₀ ht).mp (by simpa using hy')
  · have hx' := h x hx
    have hy' := h y hy
    rw [hs x hx.1] at hx'
    rw [hs y hy.1] at hy'
    apply le_antisymm
    · exact (mul_le_mul_iff_left₀ ht).mp (by simpa using hy')
    · exact (mul_le_mul_iff_left₀ (neg_pos.mpr he)).mp (by simpa using hx')

theorem ordered_pair (h : Catalogue H C Z r) (i j : Fin s) :
    Increasing H (r i) (r j) ∨ Increasing H (r j) (r i) :=
  (le_total i j).imp (h.order i j) (h.order j i)

theorem Catalogue.mixed_eq (h : Catalogue H C Z r)
    (hm : Mixed H (r i)) (hw : wall H (r i) = wall H (r j)) :
    ∀ v ∈ H, evaluate (r i) v = evaluate (r j) v := by
  obtain ⟨t,_,ht⟩ := proportional (h.active i) (h.active j) hw
  intro v hv
  rw [ht v hv,mixed_scale hm ht (ordered_pair h i j),one_mul]

theorem weak_aligned (hp : Positive H) (ha : Active H f) (hb : Active H g)
    (hw : wall H f = wall H g)
    (hs : (Above H f ∧ Above H g) ∨ (Below H f ∧ Below H g)) : Aligned H f g := by
  obtain ⟨v,hv,he⟩ := ha.cone hp
  obtain ⟨t,ht,ht'⟩ := proportional ha hb hw
  refine ⟨t,?_,ht'⟩
  rcases lt_or_gt_of_ne ht with hn | hn
  · rcases hs with ⟨a,b⟩ | ⟨a,b⟩
    · have h := b v hv
      rw [ht' v hv.1] at h
      exact (h.not_gt (mul_neg_of_neg_of_pos hn ((a v hv).lt_of_ne he.symm))).elim
    · have h := b v hv
      rw [ht' v hv.1] at h
      exact (h.not_gt (mul_pos_of_neg_of_neg hn ((a v hv).lt_of_ne he))).elim
  · exact hn

end VASS.Linear.Grouping
