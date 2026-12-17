import Proofs.Upper.Mixed.Budget
import Proofs.Upper.Mixed.Product

/-! Number of components created by a mixed store, independent of
the capacity. Only the size of each individual graph can depend
on the capacity. Full components are retained. -/

namespace VASS.Ordinary.Raw

open Exchange Store

theorem mixed_route : MixedRoute := by
  obtain ⟨c,hc⟩ := Exchange.size
  refine ⟨c,?_⟩
  intro d J i L B hd hl hv hs hw hf hi hb M
  let K := B+radius L*L
  have hk : B ≤ K := Nat.le_add_right ..
  have hx := (hb [] _ _ rfl (.nil _)).trans hk
  have hy := (hb _ [] _ (List.append_nil _).symm hw).trans hk
  have ht : InBox J.graph (Eliminate.unit i) K J.start J.word := by
    intro u v z h hu
    simpa using (hb u v z h hu).trans hk
  obtain ⟨u,hu,hp⟩ := Store.forward hw ht
  have hr := Exchange.actual hs hx hu
  obtain ⟨js,bs,hr'⟩ := component_split _ _ _ _ hr
  refine ⟨stored J i K u,Exchange.reduce hv (live hi) hx hy hr
    (Exchange.length hl (hc L).2),js,bs,hr',?_,?_⟩
  · exact (bridge_count hs hf hd hl hv hi hx le_rfl hr (limited hx hb hp) hr').trans (hc L).1
  · exact fun _ hj hm => paid (live hi) hr hr' hj hm

end VASS.Ordinary.Raw
