import Proofs.Upper.RankSchedule.Local
import Proofs.Upper.Accounting.Uniform

/-! Uniform numerical induction for local changes. In the six-counter
case the lower call goes straight to the elementary first level. -/

namespace VASS.Budget

open Ordinary

variable {b i s : ℕ} {T : ℕ → Requests} {P : ℕ → Prop}

theorem Stages.start (h : Stages b T) : Pays (T 1) (internal b 1) := by
  simp only [internal]
  exact ⟨fun x => ⟨_,le_rfl⟩,h.first⟩

theorem Stages.pays (h : Stages b T) (j : ℕ) : Pays (T (j+2)) (internal b (j+2)) := by
  induction j with
  | zero =>
    rw [internal]
    exact ⟨fun _ => ⟨_,.done⟩,fun _ _ e => (h.second _ _ e).run h.start⟩
  | succ j ih =>
    change Pays (T (j+3)) (internal b (j+3))
    rw [internal]
    exact ⟨fun _ => ⟨_,.done⟩,fun _ _ e => (h.later _ _ _ e).run ih⟩

theorem Stages.finish (h : Stages b T) (hi : 3 ≤ i) (e : Outermost b i s T P) :
    ∃ y, top b i s y ∧ P y := by
  have hl : Pays (T (i-2)) (internal b (i-2)) := by
    by_cases he : i = 3
    · subst i
      exact h.start
    · rw [show i-2 = (i-4)+2 by omega]
      exact h.pays _
  exact Schedule.run e hl

theorem schedule_bound : ScheduleBound := by
  intro b
  refine ⟨tailSize b+2,?_⟩
  intro T h i s P hi e
  obtain ⟨y,hy,hp⟩ := h.finish hi e
  exact ⟨y,top_explicit hi hy,hp⟩

end VASS.Budget
