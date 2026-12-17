import Proofs.Upper.Blocks.Tally

namespace VASS.Linear.Tally

variable {α I J : Type} [DecidableEq I] {l : List α} {x y : I → ℕ} {M : ℕ}
variable [Fintype I] [Fintype J]

theorem pieces (f : α → I) (A : J → I → ℤ) (h : Fits M A)
    (l : List α) (hz : Kernel A (counts f l)) :
    ∃ ps : List (List α), l.Perm ps.flatten ∧
      ∀ b ∈ ps, b.length ≤ Fintype.card I * box (Fintype.card I) (Fintype.card J) M ∧
        Kernel A (counts f b) := by
  let B := box (Fintype.card I) (Fintype.card J) M
  by_cases ht : ∀ i, counts f l i ≤ B
  · have hl : l.length ≤ Fintype.card I * B := by
      rw [← total f l]
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
    exact ⟨[l],by simp,by simpa using And.intro hl hz⟩
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  obtain ⟨a,b,he,ha,hb,hp⟩ := split_large h (x := counts f l) (fun j => by rw [hz j];simp)
  obtain ⟨u,v,hu,rfl,rfl⟩ := separate f l he
  obtain ⟨hp,hq⟩ := hp i hi
  have hp' : u ≠ [] := by rintro rfl;simp [counts] at hp
  have hq' : v ≠ [] := by rintro rfl;simp [counts] at hq
  obtain ⟨us,hu',hs⟩ := pieces f A h u ha
  obtain ⟨vs,hv',ht⟩ := pieces f A h v (fun j => (hb j).trans (hz j))
  refine ⟨us ++ vs,?_,fun b h => (List.mem_append.mp h).elim (hs b) (ht b)⟩
  rw [List.flatten_append]
  exact hu.trans (hu'.append hv')
termination_by l.length
decreasing_by
  all_goals
    have hl := hu.length_eq
    have h₁ := List.length_pos_of_ne_nil hp'
    have h₂ := List.length_pos_of_ne_nil hq'
    rw [List.length_append] at hl
    omega

end VASS.Linear.Tally
