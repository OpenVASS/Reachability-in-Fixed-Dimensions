import Proofs.Upper.PrivatePeaks.Pull

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace Unraised

@[simp] theorem mem : i ∈ Unraised G W p α T w ↔ i ∈ W ∧ ¬Raised G W p α T w i := by
  classical
  simp [Unraised]

theorem inside : Unraised G W p α T w ⊆ W := fun _ h => (mem.mp h).1

theorem earlier (v : List (Arc d)) :
    Unraised G W p α T (u++v) ⊆ Unraised G W p α T u := by
  intro i hi
  obtain ⟨h,h'⟩ := mem.mp hi
  exact mem.mpr ⟨h,fun h => h' (h.append v)⟩

theorem along (he : u <+: w) : Unraised G W p α T w ⊆ Unraised G W p α T u := by
  obtain ⟨v,rfl⟩ := he
  exact earlier _

theorem same (hu : Walk G p u q) (hg : Return G W W (α + effect u) q g) :
    Unraised G W p α T (u++g) = Unraised G W p α T u := by
  refine Finset.Subset.antisymm (earlier _) ?_
  intro i hi
  obtain ⟨h,h'⟩ := mem.mp hi
  exact mem.mpr ⟨h,fun e => h' (e.from_return hu h rfl (g := []) (by simpa))⟩

theorem bounded : Travel.Below (Unraised G W p α T w) α w T := by
  intro a b e i hi
  exact le_of_not_ge fun hh => (mem.mp hi).2 (.peak ⟨_,_,e,hh⟩)

variable {β : Row d}

theorem remaining (hp : Portions G B q r β w F I ps) (hu : Walk G p u q)
    (hf : Unraised G W p α T u ⊆ F) (hi : F ⊆ W)
    (he : ∀ i ∈ F, β i = α i + effect u i) :
    Unraised G W p α T (u++w) ⊆ I := by
  induction hp generalizing u with
  | nil => simpa
  | @cons P ps r w I h ht ih =>
    have he' (i) (h' : i ∈ P.guard) :
        P.exit i = α i + effect (u++P.word) i := by
      rw [Portion.exit,Pi.add_apply,he i h',effect_append,add_assoc]
    rw [← List.append_assoc]
    apply ih (hu.append h.walk) _ (h.subset.trans hi) (fun i h' => he' i (h.subset h'))
    intro j hj
    have hk := hf (earlier _ hj)
    by_contra h'
    apply (mem.mp hj).2
    refine .circuit (hu.append h.walk) h.loop (F := P.guard) ?_ ?_ ?_
      (.inl (h.gain j (Finset.mem_sdiff.mpr ⟨hk,h'⟩)))
    · intro a b e i hi
      rw [Pi.add_apply,← he' i hi]
      exact h.safe a b e i hi
    · intro i h'
      by_cases h₀ : i ∈ P.keep
      · exact (h.flat i h₀).ge
      exact (h.gain i (Finset.mem_sdiff.mpr ⟨h',h₀⟩)).le
    · intro i h'
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp h'
      apply Raised.append
      by_contra hc
      exact hn (hf (mem.mpr ⟨hi,hc⟩))

end Unraised
end VASS.Ordinary.Raw.Terminal
