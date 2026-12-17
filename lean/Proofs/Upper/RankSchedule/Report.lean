import Statements.ReportProgress
import Proofs.Upper.RankSchedule.Descendants
import Proofs.Upper.Reported.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Budget Linear Linear.Ordered Linear.Grouping

noncomputable section

namespace Lineup

variable {d h : ℕ} (L : Lineup d h) (t : Fin h → Tier) (B : ℕ)

theorem pending_length : (L.pending t).length = h := List.length_ofFn

theorem split_entry (i : Fin h) :
    L.pending t = (L.pending t).take i.val ++ L.entry t i :: (L.pending t).drop (i.val+1) := by
  have he : i.val < (L.pending t).length := by rw [pending_length]; exact i.isLt
  have hs := List.take_append_drop i.val (L.pending t)
  rw [List.drop_eq_getElem_cons he] at hs
  simpa only [pending,List.getElem_ofFn] using hs.symm

theorem replace_entry (i : Fin h) (l : List (Pending d)) (hc : Pending.children B (t i) l) :
    L.Decreases t B i l := by
  have he := Pending.Change.replace (B := B) ((L.pending t).take i.val)
      ((L.pending t).drop (i.val+1)) (L.entry t i) l hc
  rw [← split_entry] at he
  exact ⟨he,he.lt⟩

theorem withdraw {M R : ℕ} (hm : L.LowMark M R) : L.Withdrawal t B M R := by
  obtain ⟨i,b,j,hj,hs⟩ := hm
  have he := Pending.Change.withdraw (B := B) ((L.pending t).take i.val)
      ((L.pending t).drop (i.val+1)) (L.entry t i) b j hj
  rw [← split_entry] at he
  refine ⟨i,b,j,hj,hs,?_⟩
  unfold Decreases update
  rw [List.append_assoc]
  exact ⟨he,he.lt⟩

end Lineup

theorem report_progress : ReportProgress := by
  obtain ⟨c,hc⟩ := report_rule
  refine ⟨c,?_⟩
  intro d h L t B M P R N W S Q T H E hn sc hw hp hl ho
  rcases hc L M P R N W S Q T H E hn sc hw hp hl ho with h | h | ⟨i,m,f,hr⟩
  · exact .inl h
  · exact .inr (.inl (L.withdraw t B h))
  exact .inr (.inr ⟨i,m,f,hr,L.replace_entry t B i⟩)

end
end VASS.Ordinary.Raw.Terminal
