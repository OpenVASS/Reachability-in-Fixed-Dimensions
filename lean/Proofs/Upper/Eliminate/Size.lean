import Statements.Eliminate
import Proofs.Upper.Graph.Size

/-! Deleting the physical counter and illegal edges does not
increase the size of the product. -/

namespace VASS.Ordinary.Eliminate

variable {d : ℕ}

theorem config_size (i : Fin (d+1)) (x : Config (d+1)) :
    (dropConfig i x).size ≤ x.size := by
  unfold Config.size
  apply Nat.add_le_add_left
  rw [Fin.sum_univ_succAbove (fun j => (x.stock j).size + 1) i]
  exact Nat.le_add_left _ _

theorem arc_size (i : Fin (d+1)) (a : Arc (d+1)) :
    (dropArc i a).size ≤ a.size := by
  unfold Arc.size
  apply Nat.add_le_add_left
  rw [Fin.sum_univ_succAbove (fun j => (a.change j).natAbs.size + 2) i]
  exact Nat.le_add_left _ _

theorem graph_size (i : Fin (d+1)) (g : List (Arc (d+1))) :
    ((g.map (dropArc i)).map Arc.size).sum ≤ (g.map Arc.size).sum := by
  induction g with
  | nil => exact le_rfl
  | cons a g ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (arc_size i a) ih

theorem size_le (i : Fin (d+1)) (B : ℕ) (A : Instance (d+1)) :
    (remove i B A).size ≤ (Store.liftInstance A (unit i) B).size := by
  let H := Store.liftInstance A (unit i) B
  have hl : ((H.graph.filter (legal B)).map (dropArc i)).length ≤ H.graph.length := by
    rw [List.length_map]
    exact List.length_filter_le ..
  have hs : ((H.graph.filter (legal B)).map Arc.size).sum ≤ (H.graph.map Arc.size).sum :=
    (List.filter_sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_succ _) hl) (config_size i _)) (config_size i _)) ((graph_size i _).trans hs)

end VASS.Ordinary.Eliminate
