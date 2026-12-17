import Proofs.Upper.SharedPeaks.Covers

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace Share

structure Complete (G : List (Arc d)) (W : Finset (Fin d)) (p : ℕ) (α : Row d)
    (D T : ℕ) (u w : List (Arc d)) : Prop extends Follows W α D T u w where
  all : ∀ i ∈ pending W α w T, ¬Raised G W p α T u i

theorem complete (h : Follows W α D T u w) (hd : 0 < D) (hw : Walk G p u q)
    (he : ∀ v e, u = v ++ [e] → ∀ i ∈ pending W α w T, ¬Raised G W p α T v i) :
    ∃ v, Walk G q v q ∧ Complete G W p α D T u (w++v) := by
  obtain ⟨v,hv,hv',hcl⟩ := close h hd G q
  refine ⟨v,hv,hv',?_⟩
  intro i hi hr
  induction hr with
  | peak hh => exact hv'.missed _ hi hh
  | edge h' => exact he _ _ rfl _ (shrinks v hi) h'
  | @circuit u a F r i hu ha hl hn _ hg ih =>
    have hs : pending W α (w++v) T ⊆ F := by
      intro j hj
      by_contra h'
      exact ih j (Finset.mem_sdiff.mpr ⟨(mem.mp hj).1,h'⟩) h hw he hv' hcl hj
    have hq := Heights.unique hu hw
    subst r
    exact hcl _ _ ha hs hl hn i hi hg

theorem across (h : Complete G W p α D T u w) (hd : 0 < D)
    (hu : Walk G p u q) (hv : Walk G q v r) (hl : Legal W α (u++v)) :
    ∃ g, Walk G q g r ∧ Complete G W p α D T (u++v) (w++g) := by
  induction v using List.reverseRecOn generalizing r with
  | nil =>
    cases hv
    exact ⟨[],.nil _,by simpa⟩
  | append_singleton v e ih =>
    rw [← List.append_assoc] at hl ⊢
    obtain ⟨s,hv,he⟩ := hv.cut
    obtain ⟨g,hg,h'⟩ := ih hv (legal_cut hl).1
    obtain ⟨b,hb,hb'⟩ := complete (h'.trail hl) hd ((hu.append hv).append he) (by
      intro a f ha i hi
      have : u ++ v = a := by
        have := congrArg List.dropLast ha
        simpa using this
      rw [← this]
      exact h'.all i (shrinks [e] hi))
    refine ⟨g++[e]++b,(hg.append he).append hb,?_⟩
    simpa only [List.append_assoc] using hb'

theorem enter (G : List (Arc d)) (p : ℕ) (T : ℕ) (hd : 0 < D) (hx : ∀ i ∈ W, 0 ≤ α i) :
    ∃ g, Walk G p g p ∧ Complete G W p α D T [] g := by
  have hl : Legal W α [] := by
    intro a b he i hi
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
    simpa using hx _ hi
  exact complete (Follows.refl hl) hd (Walk.nil (G := G) p) (by simp)

end Share
end VASS.Ordinary.Raw.Terminal
