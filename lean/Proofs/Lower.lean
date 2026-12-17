import Proofs.Six.Main
import Proofs.Generator.Main

namespace VASS

/-- Reachability from zero to zero in ordinary dimension d is
hard at level ⌊d/2⌋, for every d ≥ 6. -/
theorem lower_bound : LowerBound := by
  intro d hd
  by_cases h : d/2 = 3
  · rw [h];exact level_three hd
  · exact level_four_and_above (by omega) (by omega)

end VASS
