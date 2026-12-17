import Proofs.Upper.MixedTree.JoinAt
import Proofs.Upper.FrameStore.Project

/-! Only ranks r and r+1 require labels. Neither visits nor bridges change. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d r L K : ℕ} {α : Type} {F : α → Journey d} {Good : α → Prop}
  {s v : Chain d} {t u : Tree d α} {W : Journey d}

theorem from_ready_at (hs : Chain.Ready K s) (ha : Chain.above (r+2) s = 0)
    (mark : ∀ W : Journey d, Chain.Ready K (.visit W) → r ≤ cycleRank W.graph → cycleRank W.graph ≤ r+1 →
      ∃ a, F a = W ∧ Good a) :
    ∃ t, LiftAt F Good r K s t ∧ (t.body F).size = s.size ∧
      t.items.length = Chain.above r s := by
  induction s with
  | visit W =>
    by_cases he : r ≤ cycleRank W.graph
    · have hr : cycleRank W.graph ≤ r+1 := by
        rw [Chain.above] at ha
        split at ha <;> omega
      obtain ⟨a,rfl,hw⟩ := mark W hs he hr
      exact ⟨_,LiftAt.high hw,rfl,by simp [items,Chain.above,he]⟩
    · have hz : Chain.above r (.visit W) = 0 := by simp [Chain.above,he]
      exact ⟨_,LiftAt.low hs hz,rfl,hz.symm⟩
  | bridge x y => exact ⟨_,LiftAt.low (s := .bridge x y) hs rfl,rfl,rfl⟩
  | join s v ih jh =>
    rw [Chain.above] at ha
    obtain ⟨t,ht,st,ct⟩ := ih hs.2.1 (by omega)
    obtain ⟨u,hu,su,cu⟩ := jh hs.2.2 (by omega)
    refine ⟨_,ht.join hu hs.1,?_,?_⟩
    · rw [body,Chain.size,st,su,Chain.size]
    · rw [items,List.length_append,ct,cu,Chain.above]

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
