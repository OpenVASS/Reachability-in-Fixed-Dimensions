import Proofs.Upper.MarkSchedule.Groups

/-! Each restart loses one mark type. The bound depends only on the two finite alphabets and the required number of complete sections. -/

namespace VASS.Linear.Greedy.Marks

variable {X A I : Type} {mark : X → Finset A} {label : A → List X → I} {a : A}
    {k h n j r m b : ℕ} {w u v t : List X} {x : X} {gs hs : List (List X)}
    {S : Finset I} {D : Finset A}

theorem schedule [Fintype I] (k : ℕ) (h : Only mark D w) (label : A → List X → I) :
    Schedule mark label k w (count k (Fintype.card I) D.card) := by
  classical
  induction D using Finset.induction_on generalizing w with
  | empty => exact (Schedule.plain h).widen (count_pos ..)
  | @insert a D ha ih =>
    have hh : Lower mark label (insert a D) a k (count k (Fintype.card I) D.card) := by
      intro u hu h₀
      exact ih (by simpa [Finset.erase_insert ha] using hu.erase h₀)
    obtain ⟨u,gs,rfl,h₁,h₂⟩ := cut_gaps mark a w
    have hl := hh u (h.part (List.subset_append_left ..)) h₁
    have hr : Ready mark (insert a D) a gs := ⟨h₂,h.part (List.subset_append_right ..)⟩
    have hu : Uses (label a) Finset.univ gs := fun _ _ => Finset.mem_univ _
    have hc := groups hh hr hu
    rw [Finset.card_univ] at hc
    rw [Finset.card_insert_of_notMem ha]
    exact (hl.join hc).widen (count_step ..)

theorem mark_schedule : MarkSchedule := by
  intro X A I _ _ mark label k w
  have h : Only mark Finset.univ w := fun _ _ => Finset.subset_univ _
  simpa only [Finset.card_univ] using schedule k h label

end VASS.Linear.Greedy.Marks
