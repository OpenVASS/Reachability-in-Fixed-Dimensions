import Proofs.Upper.Grouping.Weak

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g b : Price d} {x y : Stock d}

variable {s : ℕ} {C : Finset (Stock d)} {Z : Fin s → Set (Stock d)}
    {r : Fin s → Price d} {i j k : Fin s} {S : Finset (Fin s)}

theorem Catalogue.mixed_between (h : Catalogue H C Z r)
    (hm : Mixed H (r i)) {l : Fin s}
    (hj : Aligned H (r i) (r j)) (hl : Aligned H (r i) (r l))
    (hjk : j ≤ k) (hkl : k ≤ l) : Aligned H (r i) (r k) := by
  have he (y : Stock d) (hy : y ∈ cone H) : evaluate (r k) y = evaluate (r i) y := by
    have ha := h.order j k hjk y hy
    have hb := h.order k l hkl y hy
    exact le_antisymm (hb.trans_eq (h.mixed_eq hm hl.wall_eq _ hy.1).symm)
      ((h.mixed_eq hm hj.wall_eq _ hy.1).trans_le ha)
  refine ⟨1,zero_lt_one,fun x hx => ?_⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := h.positive.difference hx
  rw [evaluate_sub,evaluate_sub,he y hy,he z hz,one_mul]

theorem Catalogue.connected (h : Catalogue H C Z r)
    (hi : Full H (Z i) (r i)) : (band H r i).OrdConnected := by
  constructor
  intro j hj l hl k hk
  rcases hi with ⟨hm,_⟩ | ⟨hp,hd⟩
  · exact h.mixed_between hm hj hl hk.1 hk.2
  · exact h.weak_between hp hd hj hl hk.1 hk.2

theorem Catalogue.space (h : Catalogue H C Z r) (hi : Full H (Z i) (r i)) :
    Positive (wall H (r i)) ∧ dimension (wall H (r i)) + 1 = dimension H := by
  refine ⟨?_,(h.active i).dimension_eq⟩
  rcases hi with ⟨hm,_⟩ | ⟨hp,hd⟩
  · exact hm.positive h.positive
  · rw [← (h.active i).full_face hd]
    exact (zero_face _ _ hp).1

theorem zeroSpan_le {U : Set (Stock d)} (hu : U ⊆ H) : zeroSpan U f ≤ wall H f :=
  Submodule.span_le.mpr fun _ hx => mem_wall.mpr ⟨hu hx.1,hx.2⟩

theorem Catalogue.cases (h : Catalogue H C Z r) (i : Fin s) :
    Full H (Z i) (r i) ∨ Lower H (Z i) (r i) := by
  have hd := (h.active i).dimension_eq
  rcases signs H (r i) with hm | hp
  · have he := dim_le (zeroSpan_le (f := r i) (h.members i))
    by_cases hw : dimension (zeroSpan (Z i) (r i)) + 1 = dimension H
    · exact .inl (.inl ⟨hm,hw⟩)
    · exact .inr (.inl ⟨hm,by omega⟩)
  · have he := dim_le (face_le (H := H) (f := r i))
    by_cases hw : dimension (faceSpace H (r i)) + 1 = dimension H
    · exact .inl (.inr ⟨hp,hw⟩)
    · exact .inr (.inr ⟨hp,by omega⟩)

end VASS.Linear.Grouping
