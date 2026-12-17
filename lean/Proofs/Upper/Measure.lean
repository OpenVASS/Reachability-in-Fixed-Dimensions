import Proofs.Upper.Walk

/-! Every input magnitude is strictly smaller than two to the binary size. -/

namespace VASS.Ordinary

variable {d : ℕ} (A : Instance d)

theorem Instance.width_le : d ≤ A.size := by unfold size;omega
theorem Instance.count_le : A.graph.length ≤ A.size := by unfold size;omega
theorem Instance.source_le : A.source.size ≤ A.size := by unfold size;omega
theorem Instance.target_le : A.target.size ≤ A.size := by unfold size;omega

theorem Instance.arc_le {a : Arc d} (h : a ∈ A.graph) : a.size ≤ A.size := by
  suffices hb : a.size ≤ (A.graph.map Arc.size).sum by unfold size;omega
  have hg := List.mem_map_of_mem (f := Arc.size) h
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ hg

theorem nat_field {x s : ℕ} (h : x.size ≤ s) : x < 2^s := Nat.size_le.mp h

theorem Instance.src_lt {a : Arc d} (h : a ∈ A.graph) : a.src < 2^A.size := by
  apply nat_field
  have e := A.arc_le h
  unfold Arc.size at e
  omega

theorem Instance.dst_lt {a : Arc d} (h : a ∈ A.graph) : a.dst < 2^A.size := by
  apply nat_field
  have e := A.arc_le h
  unfold Arc.size at e
  omega

theorem Instance.endpoint_pc {x : Config d} (h : x.size ≤ A.size) : x.pc < 2^A.size := by
  apply nat_field
  unfold Config.size at h
  omega

theorem Instance.change_lt {a : Arc d} (h : a ∈ A.graph) (i : Fin d) :
    (a.change i).natAbs < 2^A.size := by
  apply nat_field
  have e := A.arc_le h
  unfold Arc.size at e
  have he := Finset.single_le_sum (f := fun j => (a.change j).natAbs.size+2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  dsimp only at he
  omega

theorem Instance.endpoint_lt {x : Config d} (h : x.size ≤ A.size) (i : Fin d) :
    x.stock i < 2^A.size := by
  apply nat_field
  unfold Config.size at h
  have he := Finset.single_le_sum (f := fun j => (x.stock j).size+1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  dsimp only at he
  omega

theorem Instance.stock_bound {x : Config d} {w : List (Arc d)}
    (h : Run A.graph A.source w x) (i : Fin d) :
    x.stock i ≤ (w.length + 1) * 2^A.size := by
  rw [Nat.succ_mul]
  have h₁ := h.stock_le i (2^A.size) (fun _ ha => (A.change_lt ha i).le)
  have h₂ := A.endpoint_lt A.source_le i
  omega

end VASS.Ordinary
