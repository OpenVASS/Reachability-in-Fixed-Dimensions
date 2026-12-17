import Statements.OuterDescent
import Proofs.Upper.OuterLayer.Pending
import Proofs.Upper.OuterMiddle.Proper
import Proofs.Upper.OuterCost.Divided
import Proofs.Upper.OuterCost.Theorem

/-! The number of last-rank labels is fixed by the entry bound. Only the
proper middle can add a label with an unknown affine level. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d L K P M r n h : ℕ} {H : Space d} {F Z : Journey d}
  {s t : Chain d} {u v : Mixed.Tree d (Last d)}
  {G : List (Arc d)} {x y : Config d} {A : Middle d} {C : Finset (Stock d)}

theorem positive_drop : PositiveDrop := by
  obtain ⟨a,ha⟩ := outer_divided
  obtain ⟨b,hb⟩ := outer_proper
  obtain ⟨c,hc⟩ := outer_groups
  refine ⟨a,b,c,?_⟩
  intro d r L P U F H J hr hd hf hp hl hj
  obtain ⟨C,D,hcat⟩ := span_catalogue d P
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (ha F H J hd hf hj).2 h
    exact hs.layer hr
  intro A W V X Y hw hv hcut
  constructor
  · intro he K
    rcases hb F H A J W V C D hcat hl hf hd hj hw hv hcut he with
      ⟨_,s,hs⟩|⟨s,t,ht⟩
    · exact .inl (hs.layer hr)
    · exact .inr (ht.layer hr)
  intro l q M R E T I m g he hI hlen ht hrep Q
  subst hI
  obtain ⟨s,hs⟩ := (hc F A J W V T I m g C D hcat hl hf hp hd hj hw hv hcut he hlen ht hrep).2
  obtain ⟨u,hu⟩ := hs.layer (P := P) hr
  exact ⟨u,hu.more (count_le hcat I.stem.space) le_rfl⟩

end VASS.Ordinary.Raw.Terminal.Outer
