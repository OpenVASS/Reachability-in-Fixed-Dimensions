import Statements.MixedOffers
import Proofs.Upper.MixedRoute.Call

/-! The old error belongs to the actual sweep. The terminal plan
can choose its site scale without seeing that error. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear

theorem scanned : Scanned := by
  intro d l P M h E B s K F H J W V T ht hm hs hk
  by_cases hl : Low F J W V K
  · exact .inl hl
  by_cases hc : Charge F H T E s K
  · exact .inr (.inl hc)
  obtain ⟨t,r,D,C,c,ho⟩ := ht
  refine .inr (.inr ⟨t,ho.count.trans hm,fun Y hy => (ho.ready Y hy).increase hm,?_⟩)
  intro I Y H' S hy ha hb he
  obtain ⟨u,v,hu⟩ := ho.panel Y s H' S (hm.trans hs) ha (he.trans hk) hy
  let Z := Panel.mk F C J c D (.scanned W V u v)
  refine ⟨l,r,Z,T.history,E,rfl,hu.1,hu.2,?_,?_⟩
  · intro b i hi
    apply lt_of_not_ge
    intro hn
    apply hl
    cases b
    · exact .inl ⟨i,hi,hn⟩
    · exact .inr ⟨i,hi,hn⟩
  exact fun bill => hc ⟨r,Z,rfl,ho.span,bill⟩

end VASS.Ordinary.Raw.Terminal.Mixed
