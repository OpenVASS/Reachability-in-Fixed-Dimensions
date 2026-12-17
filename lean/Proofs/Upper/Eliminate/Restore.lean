import Statements.Eliminate
import Proofs.Upper.Graph.Whole

/-! Recover the missing coordinate from the stored value. The legality
guard at the endpoints of each edge is needed for exact recovery. -/

namespace VASS.Ordinary.Eliminate

open Store

variable {d B : ℕ} {i : Fin (d+1)} {G : List (Arc (d+1))}

@[simp] theorem read_unit {m : ℕ} (i : Fin m) (x : Fin m → ℕ) :
    Linear.read (unit i) x = x i := by simp [Linear.read,unit,ite_mul]

@[simp] theorem pair_unit {m : ℕ} (i : Fin m) (v : Row m) :
    pairing (unit i) v = v i := by simp [pairing,unit,ite_mul]

def restore (i : Fin (d+1)) (B : ℕ) (x : Config d) : Config (d+1) :=
  ⟨x.pc,Fin.insertNth (α := fun _ => ℕ) i (value B x.pc).toNat x.stock⟩

theorem restore_drop {x : Config (d+1)} (h : Valid (unit i) B x) :
    restore i B (dropConfig i x) = x := by
  refine Config.eq rfl ?_
  intro j
  by_cases hj : j = i
  · subst j
    simp only [restore,dropConfig,Fin.insertNth_apply_same]
    unfold Valid at h
    rw [h,read_unit,Int.toNat_natCast]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  simp only [restore,dropConfig,Fin.insertNth_apply_succAbove]

theorem restore_edge {a : Arc (d+1)} {x y : Config d}
    (ha : a ∈ product G (unit i) B) (he : legal B a = true)
    (hf : (dropArc i a).Fires x y) :
    a.Fires (restore i B x) (restore i B y) := by
  refine ⟨hf.1,hf.2.1,fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    have hp := (edge_facts ha).2
    rw [pair_unit] at hp
    have hl := of_decide_eq_true he
    simp only [restore,Fin.insertNth_apply_same,hf.1,hf.2.1,dropArc,
      Int.toNat_of_nonneg hl.1,Int.toNat_of_nonneg hl.2]
    exact hp
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  simp only [restore,Fin.insertNth_apply_succAbove]
  exact hf.2.2 k

theorem restore_run {x y : Config d} {w : List (Arc d)}
    (h : Run (((product G (unit i) B).filter (legal B)).map (dropArc i)) x w y) :
    ∃ u, Run (product G (unit i) B) (restore i B x) u (restore i B y) ∧
      u.length = w.length := by
  induction h with
  | nil => exact ⟨_,.nil _,rfl⟩
  | cons ha hf _ ih =>
    obtain ⟨u,hu,hl⟩ := ih
    obtain ⟨a,hg,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hm,he⟩ := List.mem_filter.mp hg
    exact ⟨a::u,.cons hm (restore_edge hm he hf) hu,congrArg Nat.succ hl⟩

end VASS.Ordinary.Eliminate
