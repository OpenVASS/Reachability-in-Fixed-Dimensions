import Proofs.Upper.Aligned.Units

namespace VASS.Linear.Signed

variable {α : Type} {d M : ℕ} {f : α → Fin d → ℤ} {w : List α} {y : Fin d → ℤ}

theorem shifts (f : α → Fin d → ℤ) (y : Fin d → ℤ) (b : List (α ⊕ Fin d)) (i : Fin d) :
    (0 ≤ y i → sumRows (data f y) b i ≤ sumRows f (b.filterMap item) i) ∧
    (y i ≤ 0 → sumRows f (b.filterMap item) i ≤ sumRows (data f y) b i) := by
  induction b with
  | nil => exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  | cons a b ih =>
    unfold sumRows at *
    rcases a with a|j
    · simp only [List.map_cons,List.sum_cons,List.filterMap_cons,item,data]
      exact ⟨fun h => add_le_add le_rfl (ih.1 h),fun h => add_le_add le_rfl (ih.2 h)⟩
    · simp only [List.map_cons,List.sum_cons,List.filterMap_cons,item,data]
      split
      · constructor
        · intro h
          exact (add_le_of_nonpos_left (neg_nonpos.mpr (Int.sign_nonneg_iff.mpr h))).trans (ih.1 h)
        · intro h
          exact (ih.2 h).trans (le_add_of_nonneg_left (neg_nonneg.mpr (Int.sign_nonpos_iff.mpr h)))
      · simpa using ih

theorem bounded (h : ∀ a ∈ w, ∀ i, (f a i).natAbs ≤ M) :
    ∀ a ∈ augment f w, ∀ i, (data f (sumRows f w) a i).natAbs ≤ M+1 := by
  rintro (a|j) ha i
  · have he : a ∈ w := by
      rw [← original f w]
      exact List.mem_filterMap.mpr ⟨_,ha,rfl⟩
    exact (h a he i).trans (Nat.le_succ _)
  · rw [data]
    split
    · rcases lt_trichotomy (sumRows f w i) 0 with h|h|h
      · rw [Int.sign_eq_neg_one_of_neg h];simp
      · rw [h];simp
      · rw [Int.sign_eq_one_of_pos h];simp
    · simp

end VASS.Linear.Signed

namespace VASS.Linear

open Signed

theorem aligned_partition : AlignedPartition := by
  intro α d f w M hw
  obtain ⟨ps,hp,he⟩ := zero_sum_partition _ _ _ (bounded hw) (zero f w)
  refine ⟨ps.map (List.filterMap item),?_,?_⟩
  · have h := hp.filterMap item
    rwa [original,List.filterMap_flatten] at h
  · intro b hb
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
    refine ⟨(List.length_filterMap_le _ _).trans (he l hl).1,fun i => ?_⟩
    have h := shifts f (sumRows f w) l i
    have hh : sumRows (data f (sumRows f w)) l i = 0 := (he l hl).2 i
    rwa [hh] at h

end VASS.Linear
