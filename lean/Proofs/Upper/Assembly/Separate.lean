import Proofs.Upper.Assembly.Local

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable {A : Assembly d h} {i j : Fin h} {b : Bool} {x y : A.X → ℝ}

theorem across_same (e : ∀ b, A.Agree i b x y) (k : Fin d) :
    evaluate (A.row (.inr (i,k))) x = evaluate (A.row (.inr (i,k))) y := by
  rw [across,across,(e false).port,(e true).port]

theorem bound (ha : A.LevelData) {e : ℝ} (he : 0 ≤ e) (hx : ∀ j, |evaluate (A.row j) x| ≤ e)
    (i : Fin h) (j : A.Rows) : |evaluate (A.row j) (A.left i x) -
      evaluate (A.level i j) (Visits.project (A.endRow i false) x)| ≤ e := by
  rcases j with ⟨j,k⟩|⟨j,k⟩
  · rw [level,zero_row,sub_zero,local_eq,left_gap]
    split
    · rw [← local_eq];exact hx _
    · rw [evaluate_zero,abs_zero];exact he
  · rcases lt_trichotomy i.val j.val with hij|hij|hij
    · rw [level,if_neg (show i ≠ j from fun e => by subst i;omega),zero_row,sub_zero,
        across_same (removed hij),evaluate_zero,abs_zero]
      exact he
    · obtain rfl := Fin.ext hij
      have hl : A.Agree i false (A.left i x) x := retained le_rfl
      have hr : A.Agree i true (A.left i x) 0 := erased (Nat.lt_succ_self _)
      rw [level,if_pos rfl,across,hl.port,hr.port,annihilate ha]
      change |evaluate _ _ - evaluate _ 0 - evaluate _ _| ≤ _
      rw [evaluate_zero,sub_zero,sub_self,abs_zero]
      exact he
    · rw [level,if_neg (show i ≠ j from fun e => by subst i;omega),zero_row,sub_zero,
        across_same (kept hij)]
      exact hx _

theorem separate (ha : A.LevelData) {e : ℝ} (hx : ∀ a, 0 ≤ x a)
    (he : 0 ≤ e) (hr : ∀ j, |evaluate (A.row j) x| ≤ e) : A.system.Separate x e := by
  intro i
  obtain ⟨hl,ht⟩ := cutting i x hx
  have hu : A.Agree i false (A.left i x) x := retained le_rfl
  have hv : A.Agree i true (A.left i x) 0 := erased (Nat.lt_succ_self _)
  refine ⟨A.left i x,hl,ht,hu.project,?_,bound ha he hr i,fun j hj => ?_⟩
  · exact hv.project.trans (funext fun k => evaluate_zero _)
  · rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => hj (Fin.ext e)) with e|e
    · exact .inl (same (kept e))
    · exact .inr (same (removed e))

end Assembly
end
end VASS.Ordinary.Raw.Terminal
