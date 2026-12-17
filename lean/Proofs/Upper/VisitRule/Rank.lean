import Statements.VisitRule
import Proofs.Upper.MultiStore.Space
import Proofs.Upper.Geometry.Wall

namespace VASS.Ordinary

open Linear Linear.Ordered Linear.Grouping

variable {d B : ℕ} {G H w : List (Arc d)} {f : Row d}

theorem cycleRank_le (G : List (Arc d)) : cycleRank G ≤ d := by
  have h := (cycleSpace G).finrank_le
  simpa only [Stock,Module.finrank_pi,Fintype.card_fin] using h

theorem closed_space {p : ℕ} (hw : Walk G p w p) :
    liftRow (effect w) ∈ cycleSpace G :=
  Journey.effects_closed (Submodule.subset_span (R := ℝ)) hw

theorem cycleSpace_mono (h : H ⊆ G) : cycleSpace H ≤ cycleSpace G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨⟨_,hw⟩,_⟩,rfl⟩
  exact closed_space (hw.mono h)

theorem cycleRank_mono (h : H ⊆ G) : cycleRank H ≤ cycleRank G :=
  dim_le (cycleSpace_mono h)

theorem cycleRank_store (B : ℕ) (h : ∃ c, SimpleCycle G c ∧ cost f c ≠ 0) :
    cycleRank (Store.product G f B) < cycleRank G := by
  obtain ⟨c,hc,he⟩ := h
  have ha : Active (cycleSpace G) f := by
    refine ⟨liftRow (effect c),Submodule.subset_span ⟨c,hc,rfl⟩,?_⟩
    rw [evaluate_lift]
    exact_mod_cast (show charge f (effect c) ≠ 0 from he)
  apply lt_of_le_of_lt _ (dim_lt ha.wall_lt)
  apply dim_le
  apply Submodule.span_le.mpr
  rintro _ ⟨u,⟨⟨p,hp⟩,_⟩,rfl⟩
  have hs := List.Subset.refl (Store.product G f B)
  have hm := closed_space (Store.project_walk hs hp)
  rw [Store.projection] at hm
  have hz : charge f (effect u) = 0 := Store.cycle_zero hs hp
  exact mem_wall.mpr ⟨hm,by rw [evaluate_lift,hz,Int.cast_zero]⟩

end VASS.Ordinary
