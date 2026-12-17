import Proofs.Upper.VisitReadings.Recorded

/-! The maximum at the two ends of a visit captures every boundary, including the two outermost ones. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {K : Space d} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}

theorem Recorded.ceiling (hw : Recorded x w) (hn : w ≠ [])
    (h : ∀ V ∈ w, ∀ i ∈ J, V.read i ≤ β) :
    Ceiling J x (w.map View.item) β := by
  induction w generalizing x with
  | nil => contradiction
  | cons V w ih =>
    have he := hw.head
    have hv := h V List.mem_cons_self
    intro us hu i hi
    have h₁ := max_le_iff.mp (hv i hi)
    rw [he] at h₁
    cases us with
    | nil => simpa using h₁.1
    | cons C us =>
      obtain ⟨rfl,hu'⟩ := List.cons_prefix_cons.mp hu
      rw [moves_cons,List.sum_append,← add_assoc]
      by_cases hc : w = []
      · subst w
        have he' : us = [] := by simpa using hu'
        simpa [he'] using h₁.2
      exact ih hw.tail hc (fun _ hV => h _ (List.mem_cons_of_mem _ hV)) us hu' i hi

theorem Recorded.peak {i : Fin d} (hw : Recorded x w)
    (h : ∃ V ∈ w, β < V.read i) :
    ∃ vs, vs <+: w.map View.item ∧ β < (x+(moves vs).sum) i := by
  obtain ⟨V,hv,h⟩ := h
  obtain ⟨u,t,rfl⟩ := List.append_of_mem hv
  have he := hw u V t rfl
  rw [View.read,he] at h
  rw [List.map_append,List.map_cons]
  rcases lt_max_iff.mp h with h|h
  · exact ⟨_,List.prefix_append ..,h⟩
  refine ⟨u.map View.item++[V.item],⟨t.map View.item,by simp⟩,?_⟩
  simpa [moves_append,add_assoc] using h

theorem Recorded.future (hw : Recorded x w)
    (h : ∀ i ∈ J, ∃ V ∈ w, β < V.read i) :
    Future J x (w.map View.item) β :=
  fun _ hi => hw.peak (h _ hi)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
