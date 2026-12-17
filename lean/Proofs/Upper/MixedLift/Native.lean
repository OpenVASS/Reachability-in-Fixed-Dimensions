import Proofs.Upper.MixedLift.Join
import Proofs.Upper.SplitVisit.Theorem

/-! Retain each rank-four visit intact. Only the lower visits are split
into components when forming ordinary gaps. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d L K : ℕ} {α : Type} {F : α → Journey d} {Good : α → Prop}
  {s r : Chain d} {t u : Tree d α} {W : Journey d}

theorem from_native (hs : Outer.NativeReady 4 K s)
    (mark : ∀ W : Journey d, Used W K → cycleRank W.graph = 4 → ∃ a, F a = W ∧ Good a) :
    ∃ t, Lift F Good K s t ∧ (t.body F).size ≤ (2*K+1)*s.size ∧
      t.items.length = Chain.above 4 s := by
  induction s with
  | visit W =>
    obtain ⟨hw,hr⟩ := hs
    by_cases he : 4 ≤ cycleRank W.graph
    · obtain ⟨a,rfl,ha⟩ := mark W hw (Nat.le_antisymm hr he)
      refine ⟨_,Lift.high ha,?_,?_⟩
      · simp [body,Chain.size]
      · simp [items,Chain.above,he]
    · obtain ⟨r,hv,hp,hl,_⟩ := Chain.split_bounded hw.run hw.length hw.updates
      have hz := hp.rank 4 (Nat.lt_of_not_ge he)
      refine ⟨_,(Lift.low hv hz).visit hp,?_,?_⟩
      · rw [body,Chain.size,Nat.mul_one]
        exact hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hw.length) 1)
      · simp [items,Chain.above,he]
  | bridge x y =>
    refine ⟨_,Lift.low (s := .bridge x y) hs rfl,?_,rfl⟩
    simp [body,Chain.size]
  | join s r ih jh =>
    obtain ⟨t,ht,st,ct⟩ := ih hs.2.1
    obtain ⟨u,hu,su,cu⟩ := jh hs.2.2
    refine ⟨_,ht.join hu hs.1,?_,?_⟩
    · rw [body,Chain.size,Chain.size,Nat.mul_add]
      exact Nat.add_le_add st su
    · rw [items,List.length_append,ct,cu,Chain.above]

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
