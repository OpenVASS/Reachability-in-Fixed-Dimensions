import Proofs.Upper.GuardMap.Walk
import Proofs.Upper.GuardMap.Simulation
import Proofs.Upper.VisitRule.Rank

namespace VASS.Ordinary.Raw.GuardMap

variable {d p q r k b L M N B R : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {a e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d}

open Linear.Ordered

noncomputable def shrink (f : GuardMap d) : Stock d →ₗ[ℝ] Stock d where
  toFun v i := if f.index i = i then f.weight i * v i else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' r v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

noncomputable def expand (f : GuardMap d) : Stock d →ₗ[ℝ] Stock d where
  toFun v i := (f.weight i : ℝ)⁻¹ * v (f.index i)
  map_add' v w := by funext i;simp [mul_add]
  map_smul' r v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem shrink_row (hf : f.Sound G) (hw : Walk G p w p) :
    shrink f (liftRow (effect w)) = liftRow (effect (w.map f.edge)) := by
  funext i
  change (if f.index i = i then (f.weight i : ℝ)*effect w i else 0) =
    (effect (w.map f.edge) i : ℝ)
  split
  next h =>
    have hh := closed hf hw i
    rw [h] at hh
    rw [hh]
    simp
  next h => simp [inactive hf hw h]

theorem expand_row (hf : f.Sound G) (hw : Walk G p w p) :
    expand f (liftRow (effect (w.map f.edge))) = liftRow (effect w) := by
  funext i
  have h : (f.weight i : ℝ) ≠ 0 := by exact_mod_cast (hf.positive i).ne'
  change (f.weight i : ℝ)⁻¹ * (effect (w.map f.edge) (f.index i) : ℝ) = (effect w i : ℝ)
  rw [closed hf hw,Int.cast_mul,Int.cast_natCast,inv_mul_cancel_left₀ h]

theorem rank_le (L : Stock d →ₗ[ℝ] Stock d)
    (h : ∀ w, SimpleCycle G w → ∃ u, SimpleCycle H u ∧
      L (liftRow (effect u)) = liftRow (effect w)) : cycleRank G ≤ cycleRank H := by
  have he : cycleSpace G ≤ (cycleSpace H).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,hu,he⟩ := h _ hw
    exact ⟨_,Submodule.subset_span (show liftRow (effect u) ∈ Journey.effects H from
      ⟨_,hu,rfl⟩),he⟩
  exact (Submodule.finrank_mono he).trans (Submodule.finrank_map_le ..)

theorem rank_equality : RankEquality := by
  intro d G f hf
  apply le_antisymm
  · apply rank_le (shrink f)
    intro w hw
    obtain ⟨u,hu,rfl⟩ := pull_cycle hw
    obtain ⟨p,hp⟩ := hu.1
    exact ⟨u,hu,shrink_row hf hp⟩
  · apply rank_le (expand f)
    intro w hw
    obtain ⟨p,hp⟩ := hw.1
    exact ⟨_,(simple f hp.subset).mpr hw,expand_row hf hp⟩

end VASS.Ordinary.Raw.GuardMap
