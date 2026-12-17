import Proofs.Upper.Native.Double

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}

theorem forward_distance (hw : Walk G p w p) (h : Inside F x y w) (hz : Restores C w) :
    Return (G.map mirror) (twice F) (twice (F ∪ C)) (Fin.append x y) p (w.map mirror) := by
  refine ⟨mirror_walk hw,?_,?_⟩
  · intro a b he i hi
    obtain ⟨u,v,hu,rfl,rfl⟩ := List.map_eq_append_iff.mp he
    rcases Finset.mem_union.mp hi with hi|hi <;> obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    · rw [Fin.append_left,effect_left]
      exact (h.2 _ _ hu j hj).1
    · rw [Fin.append_right,effect_right,← sub_eq_add_neg]
      exact sub_nonneg.mpr (h.2 _ _ hu j hj).2
  · have ht (j) (hj : j ∈ F ∪ C) := (Finset.mem_union.mp hj).elim (h.1 j) (hz j)
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi <;> obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    · rw [effect_left,ht j hj]
    · rw [effect_right,ht j hj,neg_zero]

theorem back_distance
    (h : Return (G.map mirror) (twice F) (twice (F ∪ C)) (Fin.append x y) p (w.map mirror)) :
    Inside F x y w ∧ Restores C w := by
  have ht : Restores (F ∪ C) w := by
    intro i hi
    rw [← effect_left]
    exact h.zero _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  refine ⟨⟨fun i hi => ht i (Finset.mem_union_left _ hi),?_⟩,
    fun i hi => ht i (Finset.mem_union_right _ hi)⟩
  intro u v he i hi
  have h₁ := h.legal _ _ (by rw [he,List.map_append] :
    w.map mirror = u.map mirror ++ v.map mirror)
  have hs := h₁ (Fin.castAdd d i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  have hb := h₁ (Fin.natAdd d i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  rw [effect_left,Fin.append_left] at hs
  rw [effect_right,Fin.append_right] at hb
  exact ⟨hs,by omega⟩

theorem twice_mono (h : F ⊆ S) : twice F ⊆ twice S :=
  Finset.union_subset_union (Finset.image_mono _ h) (Finset.image_mono _ h)

end VASS.Ordinary.Travel
