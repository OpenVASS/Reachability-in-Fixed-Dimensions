import Statements.HeadProgress
import Proofs.Upper.FrameStore.Drop
import Proofs.Upper.ThinStore.Middle
import Proofs.Upper.RankSchedule.Descendants

/-! At full rank the old affine level has representative zero.
If a fixed-depth check failed, the bound for the coordinate store
is already known and the components can be split immediately. -/

namespace VASS.Ordinary.Raw.Terminal.Head

open Budget Linear Linear.Ordered Linear.Grouping

variable {d L B : ℕ} {F : Journey d}

theorem entire (h : cycleRank F.graph = d) : cycleSpace F.graph = ⊤ := by
  apply equal_space le_top
  change dimension (⊤ : Space d) ≤ cycleRank F.graph
  rw [h]
  simpa only [Stock,Module.finrank_pi,Fintype.card_fin] using
    (⊤ : Space d).finrank_le

theorem at_entry (hu : Used F L) (h : cycleRank F.graph = d) :
    Framed F (cycleSpace F.graph) (entry L) := by
  obtain ⟨S,hs,he⟩ := hu.small
  refine ⟨hu.enlarge (by unfold entry; omega),le_rfl,
    ⟨S,fun f hf i => (hs _ hf i).trans (by unfold entry; omega),he⟩,
    0,fun i => by simp,?_⟩
  rw [entire h]
  exact Submodule.mem_top

theorem early_split (hu : Used F L) (h : cycleRank F.graph = d) (i : Fin d)
    (hl : Limited F.graph F.start F.word i B) : Split F L B := by
  have box : Store.InBox F.graph (Eliminate.unit i) B F.start F.word := by
    intro u v y e g
    simpa only [Eliminate.read_unit,Int.natAbs_natCast] using hl u v y e g
  have ha : Active (cycleSpace F.graph) (Eliminate.unit i) := by
    rw [entire h]
    refine ⟨fun _ => 1,Submodule.mem_top,?_⟩
    change evaluate (Visits.unitRow i) (fun _ => 1) ≠ 0
    rw [Visits.eval_unit]
    exact one_ne_zero
  obtain ⟨Z,hz,_⟩ := frame_store _ _ _ _ hu box
  have hr : cycleRank Z.graph < d := by
    have hm := dim_le (hz.space _ le_rfl)
    have hh := ha.dimension_eq
    unfold cycleRank at *
    omega
  obtain ⟨s,hs,hg,he⟩ := Chain.split_visit _ _ _ _ _ hz.used.run hz.used.length hz.used.updates
  refine ⟨s,hs,⟨hg.first.trans hz.refines.first,hg.last.trans hz.refines.last,?_,?_⟩,
    hg.rank d hr,he.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz.used.length) _)⟩
  · exact fun k hk => hg.rank _ (hr.trans (h ▸ hk))
  · exact fun x y k hg' => hz.refines.project x y k (hg.project x y k hg')

end VASS.Ordinary.Raw.Terminal.Head
