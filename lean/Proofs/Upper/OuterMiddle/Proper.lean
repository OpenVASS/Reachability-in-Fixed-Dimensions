import Statements.OuterProper
import Proofs.Upper.OuterMiddle.Theorem
import Proofs.Upper.OuterGroups.Theorem

/-! Keep the exact support between the two framed sides until
its rank drops. The same sides work after that replacement. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

theorem outer_proper : OuterProper := by
  obtain ⟨a,ha⟩ := supported_middle
  refine ⟨a,?_⟩
  intro d L P X Y U F H A J W V C D hc hl hf hd hj hw hv hcut hne M
  obtain ⟨hg,s,t,hs,_⟩ := ha F J V W H L U X Y A hd hf.used hf.space hj hw hv hcut
  have hlt : cycleRank A.core.graph < dimension H := dim_lt (lt_of_le_of_ne hg.space hne)
  by_cases hlow : cycleRank A.core.graph + 2 ≤ dimension H
  · have hm : Outer.Replacement F.graph A.first A.last H L 1 0 (.visit A.core) := by
      refine ⟨⟨hg.used,hg.space,.inl hlow⟩,hg.represents,le_rfl,?_⟩
      rw [above,if_neg (by omega)]
    exact .inl ⟨hlow,_,Outer.surround hf hs hm⟩
  have heq : cycleRank A.core.graph + 1 = dimension H := by omega
  have hrank : dimension H - 1 = cycleRank A.core.graph := by omega
  obtain ⟨hr,hn,hh⟩ := Outer.child hs.left hf (Nat.le_add_left M L)
  obtain ⟨hr',hn',hh'⟩ := Outer.child hs.right hf (Nat.le_add_left M L)
  obtain ⟨_,_,hb,_⟩ := hc.subgraph F hl _ hg.sub
  refine .inr ⟨s,t,hg,hg.localSize _ hl,hb,heq,hs,hr,hr',
    (hs.compose _ hg.represents).2.2,?_,?_,?_⟩
  · rw [Chain.size,Chain.size,Chain.size]
    omega
  · rw [above,above,above]
    split <;> omega
  · rintro K n ⟨u,hu,hp,hz,hsize⟩
    rw [← hrank] at hz
    refine ⟨u,hu,hz,(hs.compose _ (hp.enlarge hg.sub)).2.2,?_,?_⟩
    · rw [Chain.size,Chain.size]
      omega
    · rw [above,above,hz]
      omega

end VASS.Ordinary.Raw.Terminal
