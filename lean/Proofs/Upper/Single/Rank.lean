import Statements.Single
import Proofs.Upper.VisitRule.Theorem
import Proofs.Upper.Visits.Values

namespace VASS.Ordinary

open Linear Linear.Ordered Linear.Grouping

variable {d : ℕ} {G : List (Arc d)} {i : Fin d}

theorem inactive_rank (h : Raw.Silent G i) : cycleRank G < d := by
  have hm : cycleSpace G ≤ wall ⊤ (Visits.unitRow i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,rfl⟩
    refine mem_wall.mpr ⟨Submodule.mem_top,?_⟩
    rw [Visits.eval_unit,liftRow,h c hc,Int.cast_zero]
  have ha : Active ⊤ (Visits.unitRow i) :=
    ⟨fun _ => 1,Submodule.mem_top,by rw [Visits.eval_unit];exact one_ne_zero⟩
  have he : dimension (⊤ : Space d) = d := by
    simp [dimension,Stock]
  exact lt_of_le_of_lt (dim_le hm) ((dim_lt ha.wall_lt).trans_eq he)

theorem full_top {A : Instance d} (h : A.stronglyConnected) : TopSlot A d := by
  refine ⟨cycleRank_le _,fun he => ⟨h,?_⟩⟩
  intro i hi
  exact False.elim ((inactive_rank hi).ne he)

end VASS.Ordinary
