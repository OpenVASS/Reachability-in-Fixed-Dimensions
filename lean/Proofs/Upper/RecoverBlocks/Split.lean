import Proofs.Upper.RecoverBlocks.Discard

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered

variable {d n p q K E L M B V T N : ℕ} {G w b : List (Arc d)}
  {W F : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}
variable {R A : ℕ} {r u t : List (Arc d)} {cs ds : List (List (Arc d))}

namespace Reclaim

theorem neutral (hc : ∀ u ∈ cs, SimpleCycle G u) (hl : G.length ≤ L)
    (hv : BoundUpdates G V) (hm : ∀ i ∈ W, (effect cs.flatten i).natAbs ≤ R) :
    ∃ ys zs, cs.Perm (ys++zs) ∧ ys.length ≤ chunkSize d (R+L*V) ∧
      Restores W zs.flatten := by
  let a : List (Arc d) := [⟨0,0,fun i => -effect cs.flatten i⟩]
  have h : ∀ u ∈ a::cs, ∀ i, (restricted W u i).natAbs ≤ R+L*V := by
    intro u hu i
    unfold restricted
    split
    · rename_i hi
      rcases List.mem_cons.mp hu with rfl|hu
      · simpa [a] using (hm i hi).trans (Nat.le_add_right R (L*V))
      exact ((hc u hu).size hl hv i).trans (Nat.le_add_left _ _)
    · simp
  have hz : Restores W (a::cs).flatten := by
    intro i _
    simp [a]
  obtain ⟨ys,zs,hp,hb,hr⟩ := discard _ _ _ h (zero_iff.mp hz)
  exact ⟨ys,zs,hp,hb,zero_iff.mpr hr⟩

theorem partition (hc : ∀ u ∈ cs, SimpleCycle G u) (hl : G.length ≤ L)
    (hv : BoundUpdates G V) (hz : Restores W cs.flatten) :
    ∃ bs : List (List (Arc d)), cs.flatten.Perm bs.flatten ∧
      ∀ b ∈ bs, Block G W (blockSize d L V) b := by
  have hb (c) (h : c ∈ cs) (i) : (restricted W c i).natAbs ≤ L*V := by
    unfold restricted
    split
    · exact (hc c h).size hl hv i
    · simp
  obtain ⟨ps,he,hs⟩ := zero_sum_partition _ _ _ hb (zero_iff.mp hz)
  refine ⟨ps.map List.flatten,by rw [← List.flatten_flatten];exact he.flatten,?_⟩
  rintro b h
  obtain ⟨l,hb,rfl⟩ := List.mem_map.mp h
  have hu (u) (h : u ∈ l) := hc u (he.symm.subset (List.mem_flatten.mpr ⟨_,hb,h⟩))
  refine ⟨?_,balanced_flatten fun _ h => (hu _ h).balanced,?_,zero_iff.mpr (hs _ hb).2⟩
  · intro a ha
    obtain ⟨u,h',ha⟩ := List.mem_flatten.mp ha
    obtain ⟨_,hw⟩ := (hu _ h').1
    exact hw.subset ha
  exact (length_flatten (fun _ h => (hu _ h).length_le.trans hl)).trans
    (Nat.mul_le_mul_right _ (hs _ hb).1)

end Reclaim
end VASS.Ordinary.Travel
