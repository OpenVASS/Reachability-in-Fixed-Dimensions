import Statements.MixedStart
import Proofs.Upper.MixedRoute.Cost
import Proofs.Upper.RankStep.Change

/-! Choose concrete jobs for the visits below six. For the original
rank-five case a bound on the whole graph suffices. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d L K a b : ℕ} {W : Journey d} {s : Chain d} {e : Entry}

theorem mark_lower (b : ℕ) (h : Used W K) (h4 : 4 ≤ cycleRank W.graph)
    (h6 : cycleRank W.graph < 6) (hc : e.cap = K) :
    ∃ j : Job d, j.visit = W ∧ j.Valid e b K := by
  by_cases he : cycleRank W.graph = 4
  · exact ⟨⟨W,cycleSpace W.graph,.last⟩,rfl,h,le_rfl,he⟩
  have hr : cycleRank W.graph = 5 := by omega
  have hv : Used W e.cap := by rw [hc]; exact h
  exact ⟨⟨W,cycleSpace W.graph,.framed⟩,rfl,h,le_rfl,hr,local_bound hv,.inl hv.length⟩

theorem mark_original (h : Head.Split W e.initial e.test ∨ Original W e.initial e.test b)
    (hu : e.initial * Store.width e.test ≤ L) :
    (∃ j : Job d, j.visit = W ∧ j.Valid e b K) ∨
    ∃ r : Chain d, Chain.Ready L r ∧ r.Represents W.graph W.start W.finish ∧
      Chain.above d r = 0 ∧ r.size ≤ 2*L+1 := by
  rcases h with ⟨r,hr,hp,hz,hs⟩ | ho
  · exact .inr ⟨r,hr.mono hu,hp,hz,hs.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hu) 1)⟩
  · exact .inl ⟨⟨W,cycleSpace W.graph,.original⟩,rfl,ho⟩

end VASS.Ordinary.Raw.Terminal.Mixed
