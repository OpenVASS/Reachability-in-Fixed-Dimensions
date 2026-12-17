import Proofs.Upper.MixedTree.ReadyAt
import Proofs.Upper.RankStep.Change
import Proofs.Upper.VisitRule.Rank

/-! A full-rank visit either keeps its label or splits into a chain below full rank. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d r L K : ℕ} {α : Type} {F : α → Journey d} {Good : α → Prop}
  {s v : Chain d} {t u : Tree d α} {W : Journey d}

theorem from_initial_at (hd : d = r+2) (hl : L ≤ K) (hs : Chain.Ready L s)
    (mark : ∀ W : Journey d, Chain.Ready K (.visit W) → r ≤ cycleRank W.graph → cycleRank W.graph ≤ r+1 →
      ∃ a, F a = W ∧ Good a)
    (full : ∀ W : Journey d, Chain.Ready L (.visit W) → cycleRank W.graph = d →
      (∃ a, F a = W ∧ Good a) ∨
      ∃ v : Chain d, Chain.Ready K v ∧ v.Represents W.graph W.start W.finish ∧
        Chain.above d v = 0 ∧ v.size ≤ 2*K+1) :
    ∃ t, LiftAt F Good r K s t ∧ (t.body F).size ≤ (2*K+1)*s.size := by
  induction s with
  | visit W =>
    by_cases he : cycleRank W.graph = r+2
    · rcases full W hs (he.trans hd.symm) with ⟨a,rfl,ha⟩|⟨v,hr,hp,hz,hl'⟩
      · exact ⟨_,LiftAt.high ha,by simp [body,Chain.size]⟩
      have hz' : Chain.above (r+2) v = 0 :=
        (congrArg (fun n => Chain.above n v) hd.symm).trans hz
      obtain ⟨t,ht,st,_⟩ := from_ready_at hr hz' mark
      exact ⟨_,ht.visit hp,by simpa only [st,Chain.size,Nat.mul_one] using hl'⟩
    · have hr : cycleRank W.graph < r+2 := lt_of_le_of_ne ((cycleRank_le _).trans hd.le) he
      have hz : Chain.above (r+2) (.visit W) = 0 := by simp [Chain.above,hr.not_ge]
      obtain ⟨t,ht,st,_⟩ := from_ready_at (hs.mono hl) hz mark
      exact ⟨_,ht,by simp [st,Chain.size]⟩
  | bridge x y =>
    exact ⟨_,LiftAt.low (s := .bridge x y) (hs.mono hl) rfl,by simp [body,Chain.size]⟩
  | join s v ih jh =>
    obtain ⟨t,ht,st⟩ := ih hs.2.1
    obtain ⟨u,hu,su⟩ := jh hs.2.2
    refine ⟨_,ht.join hu hs.1,?_⟩
    rw [body,Chain.size,Chain.size,Nat.mul_add]
    exact Nat.add_le_add st su

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
