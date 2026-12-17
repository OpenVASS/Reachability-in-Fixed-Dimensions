import Proofs.Upper.MixedLift.Join
import Proofs.Upper.FrameStore.Project

/-! An ordinary chain with no rank-six visit requires only labelling.
Neither its visits nor its bridges change. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d L K : ℕ} {α : Type} {F : α → Journey d} {Good : α → Prop}
  {s r : Chain d} {t u : Tree d α} {W : Journey d}

theorem from_ready (hs : Chain.Ready K s) (ha : Chain.above 6 s = 0)
    (mark : ∀ W : Journey d, Used W K → 4 ≤ cycleRank W.graph → cycleRank W.graph < 6 →
      ∃ a, F a = W ∧ Good a) :
    ∃ t, Lift F Good K s t ∧ (t.body F).size = s.size ∧
      t.items.length = Chain.above 4 s := by
  induction s with
  | visit W =>
    by_cases he : 4 ≤ cycleRank W.graph
    · have hr : cycleRank W.graph < 6 := by
        rw [Chain.above] at ha
        split at ha <;> omega
      obtain ⟨a,rfl,hw⟩ := mark W (Used.of_ready hs) he hr
      exact ⟨_,Lift.high hw,rfl,by simp [items,Chain.above,he]⟩
    · have hz : Chain.above 4 (.visit W) = 0 := by simp [Chain.above,he]
      exact ⟨_,Lift.low hs hz,rfl,hz.symm⟩
  | bridge x y => exact ⟨_,Lift.low (s := .bridge x y) hs rfl,rfl,rfl⟩
  | join s r ih jh =>
    rw [Chain.above] at ha
    obtain ⟨t,ht,st,ct⟩ := ih hs.2.1 (by omega)
    obtain ⟨u,hu,su,cu⟩ := jh hs.2.2 (by omega)
    refine ⟨_,ht.join hu hs.1,?_,?_⟩
    · rw [body,Chain.size,st,su,Chain.size]
    · rw [items,List.length_append,ct,cu,Chain.above]

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
