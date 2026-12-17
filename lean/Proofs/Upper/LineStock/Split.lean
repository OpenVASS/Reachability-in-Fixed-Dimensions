import Proofs.Upper.LineStock.Pair

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

namespace Matching

variable {i j : Fin n} {z u v : ℝ × (Fin n → ℝ)} {S T : Finset (Fin n)}

theorem extract_pair (hz : Solvent f z) (hne : z.2 ≠ 0) :
    ∃ u, Pair f u ∧ Solvent f (z-u) ∧ ∃ i, z.2 i ≠ 0 ∧ u.2 i = z.2 i := by
  by_cases ha : ∀ i, 0 ≤ z.2 i * f i
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨u,h₁,h₂,h₃⟩ := savings hz ha i
    exact ⟨u,h₁,h₂,i,hi,h₃⟩
  push Not at ha
  let s := univ.filter (fun i => z.2 i * f i < 0)
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using ha
  let j := s.min' hs
  have hj := (mem_filter.mp (s.min'_mem hs)).2
  have hn : z.2 j ≠ 0 := left_ne_zero_of_mul hj.ne
  have h (i) (hi : i < j) : 0 ≤ z.2 i * f i := by
    by_contra! he
    exact hi.not_ge (s.min'_le i (mem_filter.mpr ⟨mem_univ i,he⟩))
  by_cases he : ∀ i < j, z.2 i * f i = 0
  · obtain ⟨u,h₁,h₂,h₃⟩ := initial hz hj he
    exact ⟨u,h₁,h₂,j,hn,h₃⟩
  push Not at he
  obtain ⟨i,hi,hg⟩ := he
  obtain ⟨u,h₁,h₂,h₃⟩ := transfer hz ((h _ hi).lt_of_ne hg.symm) hj hi h
  refine ⟨u,h₁,h₂,?_⟩
  rcases h₃ with e|e
  · exact ⟨i,left_ne_zero_of_mul hg,e⟩
  exact ⟨j,hn,e⟩

theorem split_in (hz : Solvent f z) (hs : ∀ i ∉ S, z.2 i = 0) : Conic (Pair f) z := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    by_cases h : z.2 = 0
    · exact Conic.single ⟨hz,∅,by simp,by simp [h]⟩
    obtain ⟨u,hu,hv,i,hi,he⟩ := extract_pair hz h
    have hm : i ∈ S := by_contra (fun hn => hi (hs _ hn))
    have ht : Conic (Pair f) (z-u) := by
      apply ih (S.erase i) (Finset.erase_ssubset hm) hv
      intro j hj
      by_cases hji : j = i
      · simp [hji,he]
      have h₁ := hs j (fun hj' => hj (mem_erase.mpr ⟨hji,hj'⟩))
      have h₂ := hu.1.weights j
      have h₃ := hv.weights j
      exact le_antisymm (by rw [Prod.snd_sub,Pi.sub_apply,h₁];linarith) h₃
    simpa using ht.add (Conic.single (P := Pair f) hu)

theorem split_all (hz : Solvent f z) : Conic (Pair f) z :=
  split_in (S := univ) hz (by simp)

end Matching
end VASS.Ordinary.Raw.Terminal
