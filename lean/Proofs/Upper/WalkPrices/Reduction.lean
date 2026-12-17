import Proofs.Upper.WalkPrices.Assignment
import Proofs.Upper.WalkPrices.Storing
import Proofs.Upper.Nominal.Theorem

namespace VASS.Ordinary.Journey
open Linear.Ordered.Family

theorem walk_prices : WalkPrices := by
  intro I X J T U _ _ _ _ _ d s c F M w z W D R L V E hv hi hp h
  obtain ⟨m,hm⟩ := h.inventories
  rcases ordered_prices F M w _ z R _ hv hi hp (h.nominal m hm) with
      low | ok | ⟨i,rows,hrows⟩
  · exact .inl low
  · exact .inr (.inl ok)
  · rw [cap_cast] at hrows
    refine .inr (.inr ⟨i,m i,rows,hrows,fun k => ⟨hm i k,?_⟩⟩)
    exact Old.store (P := (F.part i).interval (fractions m D i) (z i)) (k := k)
      (h.old i k) h.positive (hm i k) ((hv.parts i).mem k) hrows

end VASS.Ordinary.Journey
