import Proofs.Upper.Nominal.Transfer
import Proofs.Upper.Reserves.Both
import Proofs.Upper.Reserves.Partition

namespace VASS.Linear.Ordered.Family

theorem ordered_prices : OrderedPrices := by
  intro I X J T U _ _ _ _ _ d s c F M w n z R E hv hi hp h
  have hs := cut_from_partition F w R hp h.nonneg h.inputs h.equations
  rcases simultaneous F M w n _ R _ hv hi hs h.design with hm | ok | ⟨i,rows,hp'⟩
  · exact .inl hm
  · exact .inr (.inl ok)
  · rw [reading_factor] at hp'
    exact .inr (.inr ⟨i,rows,h.transfer hp'⟩)

theorem travel_prices : TravelPrices := by
  intro I X J T U _ _ _ _ _ d s c F M w n z R E hv hi hp h
  exact ordered_prices F M w n z R E hv (initialize_sides F hv hi) hp h

end VASS.Linear.Ordered.Family
