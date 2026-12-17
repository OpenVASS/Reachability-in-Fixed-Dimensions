import Statements.PrivatePeaks
import Proofs.Upper.SharedPeaks.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

theorem Raised.from_return (h : Raised G W p α T w i) (hu : Walk G p u q)
    (hi : i ∈ W) (he : w = u++v) (hg : Return G W W (α + effect u) q (v++g)) :
    Raised G W p α T u i := by
  induction h generalizing v g with
  | @peak w i hh =>
    by_cases ht : Reaches α u i T
    · exact .peak ht
    rw [he] at hh
    exact .circuit hu hg.trace hg.legal (fun _ h => (hg.zero _ h).ge)
      (by simp) (.inr ((hh.later ht).early _))
  | @edge t i e h ih =>
    cases v using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at he
      exact he ▸ h.edge
    | append_singleton v e' =>
      rw [← List.append_assoc] at he
      have ht : t = u ++ v := by simpa using congrArg List.dropLast he
      exact ih hi ht (g := [e']++g) (by rwa [← List.append_assoc])
  | @circuit w f F r i hw hf hlegal hn _ hgain ih =>
    have h₀ : ∀ j ∈ W \ (W ∩ F), Raised G W p α T u j := by
      intro j hj
      obtain ⟨hj,he'⟩ := Finset.mem_sdiff.mp hj
      exact ih j (Finset.mem_sdiff.mpr ⟨hj,fun h => he' (Finset.mem_inter.mpr ⟨hj,h⟩)⟩) hj he hg
    rw [he] at hw hlegal hgain
    obtain ⟨a,hv,hg'⟩ := hg.trace.cut
    have e := Heights.unique (hu.append hv) hw
    subst a
    have h₁ : Legal (W ∩ F) (α + effect u + effect v) f := by
      intro a b h j hj
      simp only [Pi.add_apply,add_assoc]
      have := hlegal a b h j (Finset.mem_inter.mp hj).2
      simpa only [effect_append,Pi.add_apply,add_assoc] using this
    have h₂ : Legal (W ∩ F) (α + effect u + effect v + effect f) g := by
      intro a b h j hj
      obtain ⟨hw,hf⟩ := Finset.mem_inter.mp hj
      exact ((legal_cut hg.legal).2 a b h j hw).trans
        (add_le_add (le_add_of_nonneg_right (hn j hf)) le_rfl)
    have h₃ : Legal (W ∩ F) (α + effect u) (v++(f++g)) :=
      (show Legal (W ∩ F) (α + effect u) v from
        fun _ _ e _ h => (legal_cut hg.legal).1 _ _ e _ (Finset.mem_inter.mp h).1).append
          (h₁.append h₂)
    have heq (j) (hj : j ∈ W) : effect (v ++ (f ++ g)) j = effect f j := by
      have hz := hg.zero j hj
      rw [effect_append] at hz
      rw [effect_append,effect_append]
      omega
    · refine .circuit hu (hv.append (hf.append hg')) h₃ ?_ h₀ ?_
      · intro j hj
        rw [heq j (Finset.mem_inter.mp hj).1]
        exact hn j (Finset.mem_inter.mp hj).2
      rw [heq i hi]
      rcases hgain with h|h
      · exact .inl h
      have h' : Reaches (α + effect u + effect v) f i T := by
        rw [show α + effect u + effect v = α + effect (u++v) by
          funext; simp [effect_append,add_assoc]]
        exact h
      exact .inr (Reaches.join (h'.early g))

end VASS.Ordinary.Raw.Terminal
