import Proofs.Upper.Catalogue.Apply
import Proofs.Upper.WalkPrices.Reduction
import Proofs.Upper.Reserves.Both

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping Linear.Ordered.Family

theorem grouped_prices : GroupedPrices := by
  intro I X J T Y _ _ _ _ _ d n c F M w z W r D R A U L V E hv hs hp ho hl
  rcases walk_prices F M w z W D R L V E hv (initialize_sides F hv hs) hp ho with
      low | ok | ⟨i,m,rows,hr,hb⟩
  · exact .inl low
  · exact .inr (.inl ok)
  · refine .inr (.inr ⟨i,m,rows,hr,fun k => (hb k).1,?_⟩)
    exact Layout.group (P := (F.part i).interval (fun k a => (m k a : ℝ)/D) (z i))
      (b := fun k => z i k.succ) (hl i) (ho.old i) hr (fun k => (hb k).2)

end VASS.Ordinary.Journey
