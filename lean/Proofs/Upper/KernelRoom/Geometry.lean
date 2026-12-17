import Proofs.Upper.StoredChunk.Theorem
import Proofs.Upper.OuterLetters.Geometry

/-! Restrict to the active waiting coordinates after storing the small
rows. The external stock tests and their silent space stay unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

theorem working_support (hj : Supported J H) (W : Finset (Fin d)) :
    Supported ((J \ W) ∪ working H W) H := by
  intro v hv i hi
  by_cases hw : i ∈ W
  · exact of_not_not fun h => hi (Finset.mem_union.mpr
      (.inr (mem_working.mpr ⟨hw,v,hv,h⟩)))
  exact hj v hv i fun h => hi (Finset.mem_union.mpr
    (.inl (Finset.mem_sdiff.mpr ⟨h,hw⟩)))

theorem working_tests (H : Space d) (J W : Finset (Fin d)) :
    ((J \ W) ∪ working H W) \ working H W = J \ W := by
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_union]
  constructor
  · rintro ⟨h₁|h₂,h₃⟩
    · exact h₁
    exact (h₃ h₂).elim
  exact fun h => ⟨.inl h,fun he => h.2 (working_sub H W he)⟩

theorem working_active (ha : α ∈ H) (hv : Available (J \ W) α) :
    Responsive ((J \ W) ∪ working H W) H := by
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact active_responsive H i (mem_active.mpr ⟨α,ha,(hv.2 i h).ne'⟩)
  exact working_responsive H W i h

theorem working_silent (H : Space d) (hd : D ⊆ W) :
    silentSpace (silentSpace H D) (working (silentSpace H D) W) = silentSpace H W := by
  rw [silent_working]
  exact le_antisymm (fun _ h => ⟨h.1.1,h.2⟩)
    (fun _ h => ⟨⟨h.1,fun i hi => h.2 i (hd hi)⟩,h.2⟩)

theorem working_final (H : Space d) (A : Chunk d) :
    (A.keep (working (silentSpace H A.after) A.waiting)).after = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨ha,hw⟩ := Finset.mem_inter.mp hi
  obtain ⟨_,v,hv,hn⟩ := mem_working.mp hw
  exact hn (hv.2 _ ha)

theorem working_good (hc : C.Good K s h U) (hw : W ⊆ C.waiting)
    (hf : (C.keep W).after = ∅) (hr : rankOn H W = r+1) :
    (C.keep W).Good K s h U := by
  have hcard : rankOn H W ≤ W.card := (full_on_support (projected_support H W)).1
  have hp : W.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hc.run,hc.nonempty,?_,fun _ hi => hc.entry _ (hw hi),?_,
    fun _ hi => hc.ceiling _ (hw hi),fun _ hi => hc.small _ (Finset.mem_inter.mp hi).1⟩
  · rw [hf]
    exact ⟨Finset.empty_subset _,fun e => by
      obtain ⟨i,hi⟩ := hp
      exact Finset.notMem_empty i (e hi)⟩
  intro i hi
  obtain ⟨hW,hn⟩ := Finset.mem_sdiff.mp hi
  exact hc.hits _ (Finset.mem_sdiff.mpr ⟨hw hW,fun h => hn (Finset.mem_inter.mpr ⟨h,hW⟩)⟩)

end VASS.Ordinary.Raw.Terminal.Outer
