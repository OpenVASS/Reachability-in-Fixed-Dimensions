import Statements.FLInventory

namespace VASS.Ordinary.Travel.Pricing.Inventory

variable {d L p r : ℕ} {J H : Type} {G w : List (Arc d)} {S : Finset (Fin d)}
    {x : Config d} {y : List (Arc (d+1))} {Q : Query d J} {E : H → Arc d → ℤ}

theorem read_append (f : Arc d → ℤ) (u v : List (Arc d)) :
    reading f (u ++ v) = reading f u + reading f v := by simp [reading]

theorem read_times (f : Arc d → ℤ) (u : List (Arc d)) (r : ℕ) :
    reading f (copies u r) = r * reading f u := by
  simp [reading, copies, List.sum_flatten]

theorem read_diff (f g : Arc d → ℤ) (u : List (Arc d)) :
    reading (fun e => f e - g e) u = reading f u - reading g u := by
  induction u with
  | nil => simp [reading]
  | cons e u ih =>
    simp only [reading, List.map_cons, List.sum_cons] at *
    omega

variable [Fintype H]

theorem tag_pos (j : H) : 0 < tag j := by unfold tag; omega

theorem tag_injective : Function.Injective (tag (H := H)) := by
  intro i j h
  apply (Fintype.equivFin H).injective
  apply Fin.ext
  unfold tag at h
  omega

theorem tag_bound (j : H) : (tag j).natAbs ≤ Fintype.card H := by
  have h := (Fintype.equivFin H j).isLt
  unfold tag
  omega

@[simp] theorem loop_tag (j : H) : (loop d p j).change 0 = tag j := by simp [loop]

@[simp] theorem loop_change (j : H) (i : Fin d) :
    (loop d p j).change i.succ = 0 := by simp [loop]

@[simp] theorem lift_tag (e : Arc d) : (liftArc e).change 0 = 0 := by simp [liftArc]

@[simp] theorem lift_change (e : Arc d) (i : Fin d) :
    (liftArc e).change i.succ = e.change i := by simp [liftArc]

theorem mem_loops (c : H → ℕ) (e : Arc (d+1)) (h : e ∈ loops d p c) :
    ∃ j : H, e = loop d p j := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
  exact ⟨j, (List.mem_replicate.mp hj).2⟩

theorem read_loops (f : Arc (d+1) → ℤ) (c : H → ℕ) :
    reading f (loops d p c) = ∑ j, (c j : ℤ) * f (loop d p j) := by
  classical
  have h (l : List H) :
      reading f (l.flatMap fun j => List.replicate (c j) (loop d p j)) =
      (l.map fun j => (c j : ℤ) * f (loop d p j)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons, read_append, ih]
      simp [reading]
  rw [loops, h, ← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

theorem selector_loops (c : H → ℕ) (j : H) :
    reading (selector j) (loops d p c) = c j := by
  classical
  rw [read_loops]
  simp [selector, tag_injective.eq_iff]

theorem selector_lift (w : List (Arc d)) (j : H) :
    reading (selector j) (w.map liftArc) = 0 := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [List.map_cons, reading, List.sum_cons] at *
    rw [ih]
    simp [selector, (tag_pos j).ne]

theorem selector_nonneg (j : H) (y : List (Arc (d+1))) :
    0 ≤ reading (selector j) y := by
  induction y with
  | nil => exact le_rfl
  | cons e y ih =>
    change 0 ≤ selector j e + reading (selector j) y
    exact add_nonneg (by unfold selector; split <;> omega) ih

theorem selector_sub (j : H) {u v y : List (Arc (d+1))}
    (h : (y ++ u).Perm (copies v r)) :
    reading (selector j) y ≤ r * reading (selector j) v := by
  have e : reading (selector j) (y ++ u) = reading (selector j) (copies v r) :=
    (h.map (selector j)).sum_eq
  rw [read_append, read_times] at e
  exact (le_add_of_nonneg_right (selector_nonneg j u)).trans_eq e

end VASS.Ordinary.Travel.Pricing.Inventory
