import Statements.MarkedBands

/-! Among d successive bands, one loses no coordinate. Every high reading at its upper end recurs in the last group. -/

namespace VASS.Linear.Greedy.Marks

variable {d k : ℕ} {X A I : Type} {mark : X → Finset A} {a : A}
    {f : X → I} {r : X → Fin d → ℝ} {s : ℕ → ℝ}
    {w u v t : List X} {x : X} {gs hs : List (List X)}
    {S : Finset (Fin d)} {B : Finset (Profile d I)}

noncomputable def above (r : X → Fin d → ℝ) (s : ℕ → ℝ) (w : List X)
    (S : Finset (Fin d)) (j : ℕ) : Finset (Fin d) := by
  classical
  exact S.filter (fun i => ∃ x ∈ w, s j < r x i)

theorem in_above {i : Fin d} {j : ℕ} :
    i ∈ above r s w S j ↔ i ∈ S ∧ ∃ x ∈ w, s j < r x i := by
  classical
  simp [above]

theorem equal_levels (r : X → Fin d → ℝ) (w : List X) (hm : Monotone s)
    (hd : S.card < d) :
    ∃ j < d, above r s w S j = above r s w S (j+1) := by
  by_contra! he
  have h : ∀ j ≤ d, (above r s w S j).card + j ≤ S.card := by
    intro j hj
    induction j with
    | zero => exact Finset.card_le_card fun _ hi => (in_above.mp hi).1
    | succ j ih =>
      have hs : above r s w S (j+1) ⊆ above r s w S j := by
        intro i hi
        obtain ⟨hi,x,hx,hy⟩ := in_above.mp hi
        exact in_above.mpr ⟨hi,x,hx,(hm (Nat.le_succ j)).trans_lt hy⟩
      have hlt := Finset.card_lt_card (show above r s w S (j+1) ⊂ above r s w S j from
        ⟨hs,fun ht => he j hj (Finset.Subset.antisymm ht hs)⟩)
      have h' := ih (by omega)
      omega
  have := h d le_rfl
  omega

theorem find_band (hm : Monotone s) (hd : S.card < d)
    (hu : Uses (profile f r s) B gs) (hv : Full (profile f r s) B hs) :
    ∃ j J, Band r s S J j gs.flatten hs.flatten := by
  classical
  obtain ⟨j,hj,he⟩ := equal_levels r gs.flatten hm hd
  refine ⟨j,S \ above r s gs.flatten S j,hj,Finset.sdiff_subset,?_,?_⟩
  · intro x hx i hi
    exact le_of_not_gt fun h => (Finset.mem_sdiff.mp hi).2
      (in_above.mpr ⟨(Finset.mem_sdiff.mp hi).1,x,hx,h⟩)
  intro i hi
  obtain ⟨hi,h⟩ := Finset.mem_sdiff.mp hi
  have hi' : i ∈ above r s gs.flatten S j :=
    Classical.byContradiction fun hn => h (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
  rw [he] at hi'
  obtain ⟨_,x,hx,hxl⟩ := in_above.mp hi'
  obtain ⟨g,hg,hx'⟩ := List.mem_flatten.mp hx
  obtain ⟨g',hg',h'⟩ := hv _ (hu _ hg)
  let y : Fin (d+1) := ⟨j+1,by omega⟩
  have hq : (i,y) ∈ (profile f r s g').2 := by
    rw [h']
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx',hxl⟩
  obtain ⟨x',hm',hx''⟩ := (Finset.mem_filter.mp hq).2
  exact ⟨x',List.mem_flatten.mpr ⟨_,hg',hm'⟩,hx''⟩

end VASS.Linear.Greedy.Marks
