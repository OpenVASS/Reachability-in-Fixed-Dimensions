import Proofs.Upper.Assembly.Separate

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable {A : Assembly d h} {i j : Fin h} {b : Bool} {x y : A.X → ℝ}

def assign (i : Fin h) (x : A.X → ℝ) (z : (b : Bool) → (A.side i b).Y → ℝ) : A.X → ℝ :=
  A.join (fun k => x ∘ A.gapVar k)
    (Function.update (fun j b => x ∘ A.privateVar j b) i z)

variable {z : (b : Bool) → (A.side i b).Y → ℝ}

theorem assign_port (j : Fin h) (b : Bool) :
    assign i x z ∘ A.port j b = x ∘ A.port j b := by cases b <;> rfl

theorem assign_at (b : Bool) :
    assign i x z ∘ A.privateVar i b = z b := by
  funext a
  simp [Function.comp,assign,privateVar,join]

theorem assign_other (h : j ≠ i) : ∀ b, A.Agree j b (assign i x z) x := by
  intro b
  refine ⟨assign_port _ _,?_⟩
  funext a
  simp [Function.comp,assign,privateVar,join,h]

theorem row_same (t : A.Rows) :
    evaluate (A.row t) (assign i x z) = evaluate (A.row t) x := by
  rcases t with ⟨j,k⟩|⟨j,k⟩
  · rw [local_eq,local_eq];rfl
  · rw [across,across,assign_port,assign_port]

theorem strict (hx : RealStrict A.row A.mark x) (hz : ∀ b a, 0 ≤ z b a) :
    RealStrict A.row A.mark (assign i x z) := by
  refine ⟨?_,fun j => (row_same j).trans (hx.2.1 j),fun t => ?_⟩
  · rintro (⟨j,k⟩ | ⟨j,b,a⟩)
    · exact hx.1 (A.gapVar j k)
    · by_cases hj : j = i
      · subst j
        exact (hz b a).trans (congrFun (assign_at (x := x) (z := z) b) a).ge
      · exact (hx.1 (A.privateVar j b a)).trans
          (congrFun ((assign_other (x := x) (z := z) hj b).aux) a).ge
  · rw [mark_eq]
    change 0 < (assign i x z ∘ A.port t.1 t.2.1) _
    rw [assign_port]
    have h := hx.2.2 t
    rw [mark_eq] at h
    exact h

theorem entry_available (hx : RealStrict A.row A.mark x) (i : Fin h) (b : Bool) :
    Available (A.side i b).mark (x ∘ A.port i b) := by
  refine ⟨fun k => hx.1 _,fun k h => ?_⟩
  have he := hx.2.2 ⟨i,b,⟨k,h⟩⟩
  rw [mark_eq] at he
  exact he

theorem connected (ha : A.LevelData) (hx : RealStrict A.row A.mark x) (i : Fin h) :
    Visits.project (A.endRow i false) x - Visits.project (A.endRow i true) x ∈
      (A.slot i).space := by
  apply ((ha i).1 _).mpr
  intro k
  rw [evaluate_sub,annihilate ha,annihilate ha,← across]
  exact hx.2.1 _

theorem init (ha : A.LevelData)
    (hi : ∀ i b, (A.side i b).Initialize (A.slot i).active) : A.system.Initialize := by
  intro i x hx
  choose z hz ht using fun b => hi i b _ (entry_available hx i b)
  let w := assign i x z
  have hw : RealStrict A.row A.mark w := strict hx (fun b a => (hz b).1 (.inr a))
  have he (b) : Available (A.slot i).active (Visits.project (A.endRow i b) w) := by
    rw [end_eq,assign_port,assign_at]
    exact ht b
  refine ⟨w,hw,⟨hw.1,?_⟩,he false,he true,connected ha hw i,fun _ e => same (assign_other e)⟩
  rintro ⟨b,t⟩
  change 0 < evaluate (A.check i ⟨b,t⟩) (assign i x z)
  rw [check_eq,assign_port,assign_at]
  exact (hz b).2 t

theorem cut_rule : CutRule := by
  intro d h A ha hi
  exact ⟨init ha hi,fun _ hx _ he hr => separate ha hx he hr⟩

end Assembly
end
end VASS.Ordinary.Raw.Terminal
