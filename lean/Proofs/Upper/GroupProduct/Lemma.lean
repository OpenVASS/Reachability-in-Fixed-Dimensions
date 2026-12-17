import Proofs.Upper.GroupProduct.Install
import Proofs.Upper.Grouping.Report

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d s M E B : ℕ} {H : Space d} {W : Fin s → Journey d}
    {r : Fin s → Representatives d} {f : Fin s → Row d} {C : Finset (Stock d)}

theorem Route.catalogue (h : Route W H r f C M E B) :
    Catalogue H C (fun k => effects (W k).graph) f :=
  ⟨h.positive,h.active,fun i => (h.visits i).levels.effects,h.listed,h.order⟩

theorem Route.install (h : Route W H r f C M E B) {i : Fin s}
    (hi : Full H (effects (W i).graph) (f i)) : GroupProduct W H r f M E B i := by
  obtain ⟨u,hn,hu,ha,he,hw⟩ := group_normal H _ _ M h.small
    (h.catalogue.members i) (h.bounded i) (h.active i) hi
  obtain ⟨T,ht,hr⟩ := new_levels H u M _ h.small hu hn
  have ht' : Exact H u T := ht
  refine ⟨u,T,hn,he,hw,ht,ht'.transport,?_⟩
  intro j hj
  have hj' : Aligned H u (f j) := ha.trans hj
  exact ⟨hj',(h.visits j).install h.small hu hj' hn ht' hr⟩

theorem grouping_lemma : GroupingLemma := by
  intro d s W H r f C M E B h
  obtain ⟨S,hg⟩ := group_count _ _ _ _ h.catalogue
  refine ⟨S,hg,fun i hi => h.install (hg.full i hi),fun k => ?_⟩
  exact (hg.cover k).imp_right (lower_visit _ _ _ _ _ _ h.small (h.visits k).priced)

end VASS.Ordinary.Journey
