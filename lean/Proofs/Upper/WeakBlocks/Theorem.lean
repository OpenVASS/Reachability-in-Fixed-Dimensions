import Proofs.Upper.WeakBlocks.Split

namespace VASS.Ordinary.Travel.Pricing

open Linear.Timeline Matrix

variable {d L M H R C E k r h : ℕ} {I J K : Type}
  {Q : Query d J} {A : I → Arc d → ℤ} {F : Account I}
  {x : K → ℝ} {date : K → ℕ} {u v w z : List (Arc d)} {a : Arc d}

theorem weak_blocks : WeakBlocks := by
  intro d J inst G w p S A L V hl hv ha hw hz ht
  obtain ⟨bs,hp,hb⟩ := hw.blocks hl hv hz
  let B := blockSize d L V
  have bound (b) (h : b ∈ bs) (j : J) : (reading (A j) b).natAbs ≤ B*V :=
    (reading_bound (hb _ h).sub ha j).trans (Nat.mul_le_mul_right _ (hb _ h).length)
  have pos (j : J) : 0 ≤ (bs.map (reading (A j))).sum := by
    rw [← reading_flatten,← reading_perm _ hp]
    exact ht j
  obtain ⟨ps,he,hs⟩ := Linear.positive_partition (fun j => reading (A j)) bs _ bound pos
  refine ⟨(ps.map List.flatten).filter fun b => !b.isEmpty,?_,?_⟩
  · rw [drop_empty,← List.flatten_flatten]
    exact hp.trans he.flatten
  intro b h
  obtain ⟨h,hn⟩ := List.mem_filter.mp h
  obtain ⟨t,hm,rfl⟩ := List.mem_map.mp h
  have hsub (u) (e : u ∈ t) := hb u (he.symm.subset (List.mem_flatten.mpr ⟨_,hm,e⟩))
  refine ⟨(block_flatten hsub).mono (Nat.mul_le_mul_right _ (hs _ hm).1),?_,fun j => ?_⟩
  · intro ht
    simp [ht] at hn
  · rw [reading_flatten]
    exact (hs _ hm).2 j

end VASS.Ordinary.Travel.Pricing
