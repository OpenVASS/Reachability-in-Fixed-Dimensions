import Proofs.Upper.PlanarStock.Optimal
import Proofs.Upper.PlanarStock.Order
import Proofs.Upper.PlanarStock.Count

namespace VASS.Ordinary.Raw.Terminal.StockPath

theorem planar_stock : PlanarStock := by
  intro d n J α m h
  obtain ⟨a,ha⟩ := optimal h
  exact ⟨a,ha,ha.in_order,fun _ _ => ha.count⟩

end VASS.Ordinary.Raw.Terminal.StockPath
