import Statements.OuterDescent
import Proofs.Upper.OuterLayer.Separate
import Proofs.Upper.VisitRule.Rank

/-! Separate the two outcomes of the original full-rank store. A direct
drop by two ranks can be treated immediately as a last layer. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d L K P M r n h : ℕ} {H : Space d} {F Z : Journey d}
  {s t : Chain d} {u v : Mixed.Tree d (Last d)}
  {G : List (Arc d)} {x y : Config d} {A : Middle d} {C : Finset (Stock d)}

theorem first_drop (hd : d = r+2) (hf : cycleRank F.graph = d) (hi : Head.Into F L K) :
    FirstDrop F r (Head.entry L) K := by
  obtain ⟨Z,H,t,hp,hz,h,_⟩ := hi
  rcases h with ⟨_,hh,ha,hl⟩|⟨_,hh⟩
  · exact .inl ⟨Z,H,hp,hz,by omega,ha,hl⟩
  have he : dimension H = r := by omega
  obtain ⟨u,hu⟩ := expose_frame (P := Head.entry L) hz he
  have hm : (Chain.visit Z).Represents F.graph F.start F.finish := by
    refine ⟨hp.first,hp.last,?_,hp.project⟩
    intro i h
    have hl : cycleRank Z.graph < i := (cycleRank_le _).trans_lt (hf ▸ h)
    rw [Chain.above,if_neg hl.not_ge]
  exact .inr ⟨u,hu.finish hm le_rfl (by rw [Chain.above]; split <;> omega)⟩

end VASS.Ordinary.Raw.Terminal.Outer
