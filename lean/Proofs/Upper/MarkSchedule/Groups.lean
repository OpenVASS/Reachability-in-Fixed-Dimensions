import Proofs.Upper.MarkSchedule.Fragments
import Proofs.Upper.MarkSchedule.Count

/-! If a complete suffix is present, the continuation on failure contains the remainder of one gap and the fragments after it. -/

namespace VASS.Linear.Greedy.Marks

variable {X A I : Type} {mark : X → Finset A} {label : A → List X → I} {a : A}
    {k h n j r m b : ℕ} {w u v t : List X} {x : X} {gs hs : List (List X)}
    {S : Finset I} {D : Finset A}

theorem groups (hh : Lower mark label D a k n)
    (hg : Ready mark D a gs) (hu : Uses (label a) S gs) :
    Schedule mark label k gs.flatten (price k (S.card+1) n) := by
  induction S using Finset.strongInductionOn generalizing gs with
  | _ S ih =>
    have hs : Shorter mark label D a k (price k S.card n) S := by
      intro S' he us hg' hu'
      exact (ih S' he hg' hu').widen (price_mono k n (Finset.card_lt_card he))
    by_cases he : gs = []
    · subst gs
      have h₁ : Schedule mark label k [] 1 := .plain (by simp [Only])
      exact h₁.widen ((show 1 ≤ n+1 by omega).trans (price_ge ..))
    obtain ⟨g,hg'⟩ := List.exists_mem_of_ne_nil _ he
    have hne : S.Nonempty := ⟨_,hu g hg'⟩
    rcases complete_sections (label a) S gs k hne hu with
      ⟨j,hj,hf⟩|⟨us,u,vs,rfl,hb,hf⟩
    · have h₀ := fragments hh (price_ge k S.card n) hs hg hf
      have hm := Nat.mul_le_mul_right (price k S.card n) (show 2*j+1 ≤ 2*k+1 by omega)
      exact h₀.widen (hm.trans ((by omega : (2*k+1)*price k S.card n ≤
        n+(2*k+1)*price k S.card n+1).trans (price_step ..)))
    have hm : u ∈ us++u::vs := by simp
    have h₁ := hg.2.gap hm
    obtain ⟨x,t,rfl,_,ht⟩ := hg.1 _ hm
    have hr := hg.part (hs:=vs) fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have h₂ := hh t (h₁.part (List.tail_subset (x::t))) ht
    have h₃ := fragments hh (price_ge k S.card n) hs hr hf
    rw [List.flatten_append,List.flatten_cons,List.cons_append]
    exact (Schedule.trial hg.1 hu hb (h₂.join h₃)).widen (price_step ..)

end VASS.Linear.Greedy.Marks
