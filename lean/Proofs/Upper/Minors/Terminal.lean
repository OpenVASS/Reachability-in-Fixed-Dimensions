import Proofs.Upper.Minors.Relation
import Proofs.Upper.Minors.Units
import Proofs.Upper.Linear.Terminal

/-! The sharp terminal estimates now use only coefficient minors
of the original matrix. The right side occurs once in the exponent. -/

namespace VASS.Linear

theorem base_minor_estimate : BaseMinorEstimate := by
  classical
  intro I J _ _ A R B x hc hm hx
  exact base_estimate A R B x hc
    (determinantal_relations _ _ (unit_minors _ _ hm)) hx

theorem direction_minor_estimate : DirectionMinorEstimate := by
  intro I J _ A B x hi hm hx hp
  exact direction_estimate A B x hi (determinantal_relations _ _ hm) hx hp

end VASS.Linear
