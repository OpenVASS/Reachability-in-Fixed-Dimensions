import Proofs.Upper.Walk
import Statements.Search

/-! The boolean returned by search is exact at every cutoff, with no
assumptions about the graph, its dimension or the two endpoints. -/

namespace VASS.Ordinary

variable {d : ℕ} {a : Arc d} {x y : Config d}

theorem Arc.fire_iff : a.fire x = some y ↔ a.Fires x y := by
  unfold Arc.fire
  split
  · rename_i h
    let v : Config d := ⟨a.dst,fun i => ((x.stock i : ℤ) + a.change i).toNat⟩
    have hv : a.Fires x v := ⟨h.1,rfl,fun i => Int.toNat_of_nonneg (h.2 i)⟩
    exact ⟨fun e => (Option.some.inj e : v = y) ▸ hv,
      fun g => congrArg some (hv.unique g)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun g =>
      h ⟨g.1,fun i => (g.2.2 i) ▸ Int.natCast_nonneg (y.stock i)⟩)

variable (A : Instance d)

theorem Instance.search_yes (n : ℕ) (x : Config d) : (A.search n x).yes = true ↔
    ∃ w, Run A.graph x w A.target ∧ w.length ≤ n := by
  induction n generalizing x with
  | zero =>
    simp only [search,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨_,.nil _,le_rfl⟩
    · rintro ⟨w,h,e⟩
      have : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      cases h
      rfl
  | succ n ih =>
    simp only [search,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_map]
    constructor
    · rintro (rfl|⟨b,⟨a,ha,rfl⟩,hb⟩)
      · exact ⟨_,.nil _,Nat.zero_le _⟩
      · cases he : a.fire x with
        | none => simp [he] at hb
        | some y =>
          simp only [he] at hb
          obtain ⟨w,hw,le⟩ := (ih y).mp hb
          exact ⟨_,.cons ha (Arc.fire_iff.mp he) hw,Nat.succ_le_succ le⟩
    · rintro ⟨w,h,e⟩
      cases h with
      | nil => exact .inl rfl
      | @cons x y z a w ha hf h =>
        right
        refine ⟨_,⟨a,ha,rfl⟩,?_⟩
        simp only [Arc.fire_iff.mpr hf]
        exact (ih y).mpr ⟨_,h,Nat.le_of_succ_le_succ e⟩

theorem Instance.decide_iff (k c : ℕ) : (A.decideWith k c).yes = true ↔
    Short A (cutoff k c A.size) := A.search_yes _ _

theorem SearchBound.witness {P : ∀ d, Instance d → Prop} {j : ℕ → ℕ}
    (h : SearchBound P j) : WitnessBound P j := by
  obtain ⟨c,_,e⟩ := h
  exact ⟨c,fun d A hp hr => (A.decide_iff _ _).mp ((e d A hp).1.mpr hr)⟩

end VASS.Ordinary
