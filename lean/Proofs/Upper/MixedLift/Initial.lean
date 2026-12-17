import Proofs.Upper.MixedLift.Ready
import Proofs.Upper.RankStep.Change
import Proofs.Upper.VisitRule.Rank

/-! Apply the initial rank-six choice once per original visit. A split
returns a ready chain whose visits all have rank below six. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d L K : ℕ} {α : Type} {F : α → Journey d} {Good : α → Prop}
  {s r : Chain d} {t u : Tree d α} {W : Journey d}

theorem from_initial (hd : d ≤ 6) (hl : L ≤ K) (hs : Chain.Ready L s)
    (mark : ∀ W : Journey d, Used W K → 4 ≤ cycleRank W.graph → cycleRank W.graph < 6 →
      ∃ a, F a = W ∧ Good a)
    (full : ∀ W : Journey d, Chain.Ready L (.visit W) → cycleRank W.graph = 6 →
      (∃ a, F a = W ∧ Good a) ∨
      ∃ r : Chain d, Chain.Ready K r ∧ r.Represents W.graph W.start W.finish ∧
        Chain.above 6 r = 0 ∧ r.size ≤ 2*K+1) :
    ∃ t, Lift F Good K s t ∧ (t.body F).size ≤ (2*K+1)*s.size := by
  induction s with
  | visit W =>
    by_cases he : cycleRank W.graph = 6
    · rcases full W hs he with ⟨a,rfl,ha⟩|⟨r,hr,hp,hz,hl'⟩
      · exact ⟨_,Lift.high ha,by simp [body,Chain.size]⟩
      obtain ⟨t,ht,st,_⟩ := from_ready hr hz mark
      exact ⟨_,ht.visit hp,by simpa only [st,Chain.size,Nat.mul_one] using hl'⟩
    · have hr : cycleRank W.graph < 6 := lt_of_le_of_ne ((cycleRank_le _).trans hd) he
      have hz : Chain.above 6 (.visit W) = 0 := by simp [Chain.above,hr.not_ge]
      obtain ⟨t,ht,st,_⟩ := from_ready (hs.mono hl) hz mark
      exact ⟨_,ht,by simp [st,Chain.size]⟩
  | bridge x y =>
    exact ⟨_,Lift.low (s := .bridge x y) (hs.mono hl) rfl,by simp [body,Chain.size]⟩
  | join s r ih jh =>
    obtain ⟨t,ht,st⟩ := ih hs.2.1
    obtain ⟨u,hu,su⟩ := jh hs.2.2
    refine ⟨_,ht.join hu hs.1,?_⟩
    rw [body,Chain.size,Chain.size,Nat.mul_add]
    exact Nat.add_le_add st su

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
