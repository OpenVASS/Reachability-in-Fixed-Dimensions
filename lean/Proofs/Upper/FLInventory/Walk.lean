import Proofs.Upper.FLInventory.Erase
import Proofs.Upper.FLInventory.Loops

namespace VASS.Ordinary.Travel.Pricing.Inventory

variable {d L p r : ℕ} {J H : Type} {G w : List (Arc d)} {S : Finset (Fin d)}
    {x : Config d} {y : List (Arc (d+1))} {Q : Query d J} {E : H → Arc d → ℤ}

variable [Fintype H]

theorem graph_cases {e : Arc (d+1)} (h : e ∈ (encode Q E).graph) :
    (∃ a ∈ Q.graph, e = liftArc a) ∨ ∃ j : H, e = loop d Q.base.pc j := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨a, ha, rfl⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨j, rfl⟩

theorem loop_in (j : H) : loop d Q.base.pc j ∈ (encode Q E).graph := by
  exact List.mem_append_right _ (List.mem_map.mpr ⟨j, by simp, rfl⟩)

theorem erase_loops (c : H → ℕ) : erase (loops d p c) = [] := by
  have h (z : List (Arc (d+1))) (hz : z ⊆ loops d p c) : erase z = [] := by
    induction z with
    | nil => rfl
    | cons e z ih =>
      obtain ⟨j, rfl⟩ := mem_loops c e (hz List.mem_cons_self)
      have hi := ih (fun _ h => hz (List.mem_cons_of_mem _ h))
      simpa [erase, (tag_pos j).ne'] using hi
  exact h _ (by exact fun _ h => h)

@[simp] theorem erase_word (Q : Query d J) (E : H → Arc d → ℤ) :
    erase (encode Q E).word = Q.word := by
  simp [encode, erase_loops]

theorem walk_loops (c : H → ℕ) :
    Walk (encode Q E).graph Q.base.pc (loops d Q.base.pc c) Q.base.pc := by
  have h (z : List (Arc (d+1))) (hz : z ⊆ loops d Q.base.pc c) :
      Walk (encode Q E).graph Q.base.pc z Q.base.pc := by
    induction z with
    | nil => exact .nil _
    | cons e z ih =>
      obtain ⟨j, rfl⟩ := mem_loops c e (hz List.mem_cons_self)
      exact .cons (loop_in _) (ih (fun _ h => hz (List.mem_cons_of_mem _ h)))
  exact h _ (fun _ h => h)

theorem walk_extend {q : ℕ} (hw : Walk Q.graph p w q)
    (hy : Walk (encode Q E).graph q y r) :
    Walk (encode Q E).graph p (w.map liftArc ++ y) r := by
  induction hw with
  | nil => exact hy
  | @cons e w q he hw ih =>
    exact .cons (a := liftArc e) (List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩))
      (ih hy)

theorem walk_erase (hy : Walk (encode Q E).graph p y r) :
    Walk Q.graph p (erase y) r := by
  induction hy with
  | nil => exact .nil _
  | @cons e z q he hw ih =>
    rcases graph_cases he with ⟨a, ha, rfl⟩ | ⟨j, rfl⟩
    · have he' : erase (liftArc a :: z) = a :: erase z := by simp [erase]
      rw [he']
      exact Walk.cons ha ih
    · have he' : erase (loop d Q.base.pc j :: z) = erase z := by
        simp [erase, (tag_pos j).ne']
      rw [he']
      exact ih

theorem walk_edges {G' : List (Arc d)} (hw : Walk G' p w r) : w ⊆ G' := by
  induction hw with
  | nil => simp
  | cons h _ ih => exact List.cons_subset.mpr ⟨h, ih⟩

theorem effect_erase (hy : y ⊆ (encode Q E).graph) (i : Fin d) :
    effect y i.succ = effect (erase y) i := by
  change reading (fun e => e.change i.succ) y = reading (fun e => e.change i) (erase y)
  rw [← reading_lift]
  unfold reading
  congr 1
  apply List.map_congr_left
  intro e he
  rcases graph_cases (hy he) with ⟨a, _, rfl⟩ | ⟨j, rfl⟩
  · simp [lift]
  · simp [lift, (tag_pos j).ne']

end VASS.Ordinary.Travel.Pricing.Inventory
