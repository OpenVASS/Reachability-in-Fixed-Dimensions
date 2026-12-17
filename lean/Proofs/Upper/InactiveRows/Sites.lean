import Proofs.Upper.InactiveRows.Peaks

/-! Every restored site has the same movement and the same cut.
Inactive rows reappear as actual guards in each site. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}

theorem InactiveRows.ready (hf : InactiveRows G z I) (hs : Y.graph ⊆ G)
    (hp : Y.pc = z.pc) (he : Y.old = marking z) (hy : Y.Ready M) :
    (Site.guardRows I Y).Ready M := by
  refine ⟨hy.length,hy.updates,?_,?_⟩
  · intro i _
    change 0 ≤ Y.old i
    rw [he]
    exact Int.natCast_nonneg _
  rcases hy.offered with ⟨hg,ho⟩ | ⟨hg,ho⟩
  · rw [hp,he] at ho
    left
    change Y.guard ∪ I = Y.test ∪ I ∧ Offers Y.graph (Y.test ∪ I) Y.pc Y.old Y.move
    rw [hg,hp,he]
    exact ⟨rfl,hf.offers hs ho⟩
  rw [hp,he] at ho
  right
  change Y.guard ∪ I ⊆ Y.test ∪ I ∧ Committed Y.graph (Y.test ∪ I) (Y.guard ∪ I)
    Y.pc Y.old M Y.move
  rw [hp,he]
  exact ⟨Finset.union_subset_union hg (Finset.Subset.refl _),hf.committed hs ho⟩

theorem InactiveRows.permitted (hf : InactiveRows G A.start (A.waiting \ D))
    (hd : D ⊆ A.waiting) (hy : Permitted G (A.keep D) M T k Y) :
    Permitted G A M T k (Site.guardRows (A.waiting \ D) Y) := by
  obtain ⟨hr,hs,he,⟨z,hz,hp,ho⟩,ha⟩ := hy
  change Y.test = D at he
  change Run G A.start (A.word.take k) z at hz
  refine ⟨(hf.next hz).ready hs hp ho hr,hs,?_,⟨z,hz,hp,ho⟩,?_⟩
  · change Y.test ∪ (A.waiting \ D) = A.waiting
    rw [he]
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun hi => hd hi) And.left,
      fun hi => (em (i ∈ D)).imp_right (fun hn => ⟨hi,hn⟩)⟩
  intro i hi
  obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hi
  change i ∉ Y.guard ∪ (A.waiting \ D) at hn
  have h₁ : i ∈ D :=
    of_not_not fun h => hn (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hw,h⟩)))
  have h₂ : i ∉ Y.guard := fun h => hn (Finset.mem_union.mpr (.inl h))
  exact hf.raised (ha i (Finset.mem_sdiff.mpr ⟨h₁,h₂⟩))

theorem InactiveRows.peaks (hf : InactiveRows G A.start (A.waiting \ D))
    (hd : D ⊆ A.waiting) (ht : AtPeaks G (A.keep D) M T a b t) :
    AtPeaks G A M T a b (t.map (Site.guardRows (A.waiting \ D))) := by
  induction ht with
  | nil h => exact .nil h
  | cons h₁ h₂ hy _ ih => exact .cons h₁ h₂ (hf.permitted hd hy) ih

@[simp] theorem Site.guardRows_moves (I : Finset (Fin d)) (t : List (Site d)) :
    (t.map (Site.guardRows I)).map Site.move = t.map Site.move := by
  rw [List.map_map]
  rfl

end VASS.Ordinary.Raw.Terminal
