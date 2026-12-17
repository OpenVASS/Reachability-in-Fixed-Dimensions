import Proofs.Upper.MixedProjection.Theorem

/-! A single mixed store suffices whenever the stored coordinates
have rank one. More generally, the exact map already restores any
additional coordinates determined by the stored rows on H. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F I D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {i j : Fin d} {A' J Z : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem silent_extension (H : Space d) (hd : D ⊆ I) (hr : rankOn H I ≤ rankOn H D) :
    silentSpace H D = silentSpace H I := by
  symm
  have h : silentSpace H I ≤ silentSpace H D := fun _ hv => ⟨hv.1,fun _ h => hv.2 _ (hd h)⟩
  apply equal_space h
  have := rank_sum H D
  have := rank_sum H I
  omega

theorem ExactMap.extend_rows (hs : ExactMap G K f D) (hg : cycleSpace G ≤ H)
    (hd : D ⊆ I) (hr : rankOn H I ≤ rankOn H D) :
    ExactMap G K f I := by
  refine ⟨hs.edge,?_⟩
  intro p w hw i hi
  have h := hs.space hg (closed_space hw)
  rw [silent_extension H hd hr] at h
  have he := h.2 _ hi
  change (effect w i : ℝ) = 0 at he
  exact_mod_cast he

theorem MixedProduct.one_row (hm : MixedProduct J Z W i f L B M)
    (hj : J.graph ⊆ G) (hg : cycleSpace G ≤ H) (hi : i ∈ D) (hs : BothSigns J.graph i)
    (hr : rankOn H D ≤ 1) :
    ExactRun G Z.graph f D J.start J.finish J.word Z.start Z.finish Z.word ∧
    InactiveRows Z.graph Z.start (W \ working (silentSpace H D) W) := by
  have hp : cycleSpace J.graph ≤ H := (cycleSpace_mono hj).trans hg
  have he := hr.trans ((live_rank hs).trans (rankOn_le hp {i}))
  have hd : ({i} : Finset (Fin d)) ⊆ D := Finset.singleton_subset_iff.mpr hi
  have hf := hm.path.toExactMap.extend_rows hp hd he
  have ht : W \ working (silentSpace H D) W ⊆
      W \ working (silentSpace (cycleSpace J.graph) {i}) W := by
    rw [← silent_extension H hd he]
    intro j h
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp h
    refine Finset.mem_sdiff.mpr ⟨hw,fun h => hn ?_⟩
    obtain ⟨_,v,hv,hne⟩ := mem_working.mp h
    exact mem_working.mpr ⟨hw,v,⟨hp hv.1,hv.2⟩,hne⟩
  exact ⟨⟨⟨fun _ h => hj (hf.edge _ h),hf.restore⟩,hm.path.walk,hm.path.first,hm.path.last,
    hm.path.initial,hm.path.final,hm.path.word⟩,fun _ h => hm.inactive.floor _ (ht h),
    fun _ h => hm.inactive.zero _ (ht h)⟩

end VASS.Ordinary.Raw.Terminal
