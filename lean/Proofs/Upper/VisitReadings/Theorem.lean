import Proofs.Upper.VisitReadings.Trial
import Proofs.Upper.MarkedAsk.Theorem

/-! Apply the finite schedule once to any recorded word. The number of height tests depends only on the original alphabets and the local request cost. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {K : Space d} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}

theorem ReadingRules.mark {Y : Stock d → List (Visit d P) → Prop}
    (rule : ReadingRules G C K T β s Y μ R p q k e) (hs : Monotone s) :
    MarkRules G C T View.item (RecordData Y) (View.faces K T β)
      (fun _ => profile View.char View.read s) μ R p q (k+2) e := by
  refine ⟨fun _ _ _ h => rule.split_data h,?_,?_⟩
  · rintro w hw a b x hv ⟨h,hy⟩ hp
    exact rule.plain _ _ _ _ hv hy hp (h.plain hw)
  intro S gs V t hs' B hg hu hb j hi hj h
  exact rule.trial hs hg hu hb hi hj h

theorem reading_request : ReadingRequest := by
  intro d P G C K T β s Y μ R p q k e test hm hs rule a b x cs hv hy hp
  obtain ⟨w,hw,rfl⟩ := view_exists x cs
  exact marked_ask G C T View.item (RecordData Y) (View.faces K T β)
    (fun _ => profile View.char View.read s) μ R p q (k+2) e test hm (rule.mark hs)
    w a b x hv ⟨hw,hy⟩ hp

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
