import Statements.VisitReadings
import Proofs.Upper.PaidVisits.Failure

/-! The entries of an annotated word continue to agree after any cut. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {K : Space d} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}

theorem Recorded.split (hw : Recorded x (u++v)) :
    Recorded x u ∧ Recorded (x+(moves (u.map View.item)).sum) v := by
  constructor
  · intro l W t h
    exact hw l W (t++v) (by simp [h])
  intro l W t h
  have he := hw (u++l) W t (by simp [h])
  simpa only [List.map_append,moves_append,List.sum_append,add_assoc] using he

theorem Recorded.head (hw : Recorded x (V::t)) : V.entry = x := by
  simpa using hw [] V t rfl

theorem Recorded.begins (hw : Recorded x w) (h : Begins (View.faces K T β) S w) :
    LowFace K T S x β := by
  classical
  obtain ⟨V,t,rfl,hv⟩ := h
  rw [← hw.head]
  exact (Finset.mem_filter.mp hv).2

theorem view_exists (x : Stock d) (cs : List (Visit d P)) :
    ∃ w : List (View d P), Recorded x w ∧ w.map View.item = cs := by
  induction cs generalizing x with
  | nil => exact ⟨[],by simp [Recorded],rfl⟩
  | cons C cs ih =>
    obtain ⟨w,hw,rfl⟩ := ih (x+C.moves.sum)
    refine ⟨⟨C,x⟩::w,?_,rfl⟩
    intro l V t h
    cases l with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      simp
    | cons D l =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      simpa only [List.map_cons,moves_cons,List.sum_append,add_assoc] using hw l V t rfl

theorem Recorded.tail (hw : Recorded x (V::t)) :
    Recorded (x+V.item.moves.sum) t := by
  simpa using (Recorded.split (u:=[V]) (v:=t) hw).2

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
