import Statements.MarkedBands
import Proofs.Upper.MarkSchedule.Gaps

/-! A complete group on profiles is complete on the underlying letters. Each nonempty block of gaps begins at its own mark. -/

namespace VASS.Linear.Greedy.Marks

variable {d k : ℕ} {X A I : Type} {mark : X → Finset A} {a : A}
    {f : X → I} {r : X → Fin d → ℝ} {s : ℕ → ℝ}
    {w u v t : List X} {x : X} {gs hs : List (List X)}
    {S : Finset (Fin d)} {B : Finset (Profile d I)}

noncomputable def letters (B : Finset (Profile d I)) : Finset I := by
  classical
  exact B.biUnion Prod.fst

theorem in_letters {i : I} : i ∈ letters B ↔ ∃ b ∈ B, i ∈ b.1 := by
  classical
  simp [letters]

theorem uses_letters (h : Uses (profile f r s) B gs) : Uses f (letters B) gs.flatten := by
  classical
  intro x hx
  obtain ⟨w,hw,hx⟩ := List.mem_flatten.mp hx
  exact in_letters.mpr ⟨_,h _ hw,List.mem_toFinset.mpr (List.mem_map_of_mem hx)⟩

theorem full_letters (h : Full (profile f r s) B gs) : Full f (letters B) gs.flatten := by
  classical
  intro i hi
  obtain ⟨b,hb,hbi⟩ := in_letters.mp hi
  obtain ⟨w,hw,rfl⟩ := h _ hb
  have hh : i ∈ (w.map f).toFinset := hbi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
  exact ⟨_,List.mem_flatten.mpr ⟨_,hw,hx⟩,rfl⟩

theorem complete_letters (h : Blocks (profile f r s) B k gs) :
    Complete f (letters B) k gs.flatten := by
  induction h with
  | nil => exact .nil
  | cons h _ _ ih =>
    rw [List.flatten_append]
    exact .cons (full_letters h) ih

theorem begins_group (h : Marked mark a gs) (hn : gs ≠ []) :
    Begins mark a gs.flatten := by
  cases gs with
  | nil => contradiction
  | cons w gs =>
    obtain ⟨x,t,rfl,ha,_⟩ := h w List.mem_cons_self
    exact ⟨x,t++gs.flatten,rfl,ha⟩

theorem begins_block (h : Marked mark a gs) (hb : Blocks (profile f r s) B (k+1) gs) :
    Begins mark a gs.flatten := by
  apply begins_group h
  cases hb
  simp

end VASS.Linear.Greedy.Marks
