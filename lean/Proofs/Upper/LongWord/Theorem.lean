import Proofs.Upper.LongWord.Step

/-! Close the two tests at each inherited level. The count at
a word is chosen before the local update cost. The same constants
then work at every depth of the induction. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}
variable {Q : Range} {Z : Space d} {B' : ℕ}

open Alphabet

variable {D₀ Q₀ Q₁ : Range} {g₀ g₁ f₀ f₁ : ℕ}

theorem LongAt.relax {c' : ℕ} (hw : LongAt Q r c f g) (hc : c ≤ c') : LongAt Q r c' f g := by
  intro d L a b P G A H T x cs R sc hd hP hab hv ht hn hp hR p q z hl
  obtain ⟨i,l,h₁,h₂⟩ := hw G A H T x cs R sc hd hP hab hv ht hn hp hR p q z hl
  exact ⟨i,l,h₁,h₂.relax hc le_rfl le_rfl le_rfl⟩

theorem initial_base : ∃ e b, ∀ c e', b ≤ c → e ≤ e' → Inherited Initial e' c 2 := by
  obtain ⟨e,b,ha⟩ := affine_base
  refine ⟨e,b,?_⟩
  intro c e' hc he d L a l X h G A H T x m sc hd hl ho hp hX
  obtain ⟨hs,ht⟩ := hd
  exact ha c hc G A H T x m sc (by rwa [rank_supported hs]) hl ho hp
    ((price.mono he le_rfl).trans hX)

theorem initial_cases (hr : 3 ≤ r) (h : AfterOne r p V T) :
    LightWord r p V T ∨ Initial (r-1) p V T ∨
      (Critical r p V T ∧ ∀ l, l < p → Initial (r-1) l V T) := by
  obtain ⟨hs,hd⟩ := h
  by_cases hl : LightWord r p V T
  · exact Or.inl hl
  by_cases h₁ : p+dimension V ≤ 2*(r-1)+1
  · exact Or.inr (Or.inl ⟨hs,h₁⟩)
  unfold LightWord at hl
  rw [rank_supported hs] at hl
  exact Or.inr (Or.inr ⟨⟨hs,by omega,by omega,by omega,by omega⟩,fun l h => ⟨hs,by omega⟩⟩)

theorem initial_step (h : Initial r p V T) (l : ℕ) (hl : l < p) : AfterOne r l V T :=
  ⟨h.1,by have := h.2;omega⟩

theorem affine_of_long (h : LongWord) : AffineWord := by
  obtain ⟨c,f,g,hw⟩ := h
  obtain ⟨e₀,b₀,base⟩ := initial_base
  obtain ⟨s,b₁,step⟩ := word_step g
  obtain ⟨e₁,down⟩ := inherited_step s
  let e := e₀+e₁
  obtain ⟨w,go⟩ := step e f
  obtain ⟨b₂,hb⟩ := down w
  let u := c+b₀+b₁+b₂
  have ht (r : ℕ) (hr : 3 ≤ r) (ih : Inherited Initial e u (r-1)) :
      WordAt AfterOne r u w s :=
    go hr (by unfold u;omega) ih (LongAt.relax (hw r hr) (by unfold u;omega))
      (fun _ _ => initial_cases hr)
  have hi (j : ℕ) (hj : 2 ≤ j) : Inherited Initial e u j := by
    induction j,hj using Nat.le_induction with
    | base =>
      intro d L a l X h G A H T x m
      exact base u e (by unfold u;omega) (Nat.le_add_right ..) G A H T x m
    | succ j hj ih =>
      have hr : 3 ≤ j+1 := by omega
      intro d L a l X h G A H T x m
      exact hb hr (Nat.le_add_left ..) (by unfold u;omega)
        (fun _ _ => initial_step) (ht (j+1) hr ih) G A H T x m
  exact ⟨u,w,s,fun r hr => ht r (by omega) (hi (r-1) (by omega))⟩

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary

theorem even_from_long : EvenFromLong := fun h =>
  even_from_word (Raw.Terminal.Outer.RankSelection.affine_of_long h)

end VASS.Ordinary
