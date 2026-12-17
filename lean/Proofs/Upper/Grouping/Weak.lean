import Proofs.Upper.Grouping.Order

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g b : Price d} {x y : Stock d}

variable {s : ℕ} {C : Finset (Stock d)} {Z : Fin s → Set (Stock d)}
    {r : Fin s → Price d} {i j k : Fin s} {S : Finset (Fin s)}

theorem wall_of_face_inclusion (ha : Active H f) (hb : Active H g)
    (hf : dimension (faceSpace H f) + 1 = dimension H)
    (hs : face H f ⊆ face H g) : wall H f = wall H g := by
  have hle : wall H f ≤ wall H g := by
    rw [← ha.full_face hf]
    exact (Submodule.span_mono hs).trans face_le
  have h₁ := ha.dimension_eq
  have h₂ := hb.dimension_eq
  exact equal_space hle (by omega)

theorem weak_ordered (ho : Increasing H f g)
    (hp : (Above H f ∧ Above H g) ∨ (Below H f ∧ Below H g)) :
    face H f ⊆ face H g ∨ face H g ⊆ face H f := by
  rcases hp with ⟨ha,_⟩ | ⟨_,hb⟩
  · right
    intro x hx
    exact ⟨hx.1,le_antisymm ((ho x hx.1).trans_eq hx.2) (ha _ hx.1)⟩
  · left
    intro x hx
    exact ⟨hx.1,le_antisymm (hb _ hx.1) (hx.2.symm.trans_le (ho x hx.1))⟩

theorem Catalogue.weak_pair (h : Catalogue H C Z r)
    (hp : (Above H (r i) ∧ Above H (r j)) ∨ (Below H (r i) ∧ Below H (r j)))
    (hi : dimension (faceSpace H (r i)) + 1 = dimension H)
    (hj : dimension (faceSpace H (r j)) + 1 = dimension H) :
    Aligned H (r i) (r j) := by
  apply weak_aligned h.positive (h.active i) (h.active j) _ hp
  have hle : face H (r i) ⊆ face H (r j) ∨ face H (r j) ⊆ face H (r i) := by
    rcases ordered_pair h i j with ho | ho
    · exact weak_ordered ho hp
    · exact (weak_ordered ho (hp.imp And.symm And.symm)).symm
  rcases hle with h' | h'
  · exact wall_of_face_inclusion (h.active i) (h.active j) hi h'
  · exact (wall_of_face_inclusion (h.active j) (h.active i) hj h').symm

theorem Catalogue.weak_between (h : Catalogue H C Z r)
    (hp : Above H (r i) ∨ Below H (r i)) (hd : dimension (faceSpace H (r i)) + 1 = dimension H)
    {l : Fin s} (hj : Aligned H (r i) (r j)) (hl : Aligned H (r i) (r l))
    (hjk : j ≤ k) (hkl : k ≤ l) : Aligned H (r i) (r k) := by
  apply weak_aligned h.positive (h.active i) (h.active k)
  · apply wall_of_face_inclusion (h.active i) (h.active k) hd
    intro x hx
    have ha := h.order j k hjk x hx.1
    have hb := h.order k l hkl x hx.1
    have hxj : x ∈ face H (r j) := hj.face_eq ▸ hx
    have hxl : x ∈ face H (r l) := hl.face_eq ▸ hx
    exact ⟨hx.1,le_antisymm (hb.trans_eq hxl.2) (hxj.2.symm.trans_le ha)⟩
  · rcases hp with ha | hb
    · exact .inl ⟨ha,fun x hx => (hj.above ha x hx).trans (h.order _ _ hjk _ hx)⟩
    · exact .inr ⟨hb,fun x hx => (h.order _ _ hkl _ hx).trans (hl.below hb x hx)⟩

end VASS.Linear.Grouping
