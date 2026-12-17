import Proofs.Upper.TileSupply.Theorem
import Statements.BandPosition

/-! The two ends of a nonfree site can be charged to the same count
of failed initial cuts. This includes a possible last edge after the
last successful cut. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop}
    {P N D : ℕ}
    {E : Band} {X : Place d}

theorem Band.Sized.pos (he : E.Sized d) : 0 < E.length := by
  exact lt_of_lt_of_le (Nat.mul_pos he.scale (by omega)) he.large

theorem Band.Sized.top (he : E.Sized d) : E.low < E.top := by
  have h := (Nat.le_mul_of_pos_left _ he.scale).trans he.large
  have h' : E.length ≤ E.budget := Nat.le_mul_of_pos_right _ he.edge
  unfold Band.top
  omega

theorem within_budget (hu : w ⊆ G) (hv : BoundUpdates G E.edge)
    (hn : w.length ≤ E.length) (i : Fin d) : (effect w i).natAbs ≤ E.budget :=
  (effect_bound hu i _ (fun a ha => hv a ha i)).trans (Nat.mul_le_mul_right _ hn)

theorem near_ends (hu : w ⊆ G) (hv : BoundUpdates G L)
    (hg : ∀ u a v, w = u ++ a::v → good (x + effect u) → (x + effect u) i ≤ (m:ℤ)) :
    missed good x w = w.length ∨
      (x i ≤ (m + L * missed good x w : ℕ) ∧
        x i + effect w i ≤ (m + L * (missed good x w + 1) : ℕ)) := by
  induction w generalizing x with
  | nil => exact Or.inl rfl
  | cons a w ih =>
    have h := effect_bound hu i L (fun a ha => hv a ha i)
    rw [List.length_cons,Nat.mul_comm _ L] at h
    obtain ⟨ha,hw⟩ := List.cons_subset.mp hu
    have hc := hv a ha i
    have h₀ : good x → x i ≤ m := by simpa [zero_effect] using hg [] a w rfl
    have ht := ih hw (x := x + a.change) (by
      intro u b v he
      simpa only [step_effect,add_assoc] using hg (a :: u) b v (by simp [he]))
    rw [missed,List.length_cons]
    by_cases hx : good x
    · rw [if_pos hx,zero_add]
      right
      have := h₀ hx
      refine ⟨by omega,?_⟩
      rcases ht with ht|⟨-,ht⟩
      · rw [ht]
        omega
      rw [effect_cons,← add_assoc]
      exact ht
    rw [if_neg hx,Nat.one_add]
    rcases ht with ht|⟨h₁,h₂⟩
    · exact Or.inl (by rw [ht])
    right
    simp only [Pi.add_apply] at h₁ h₂
    rw [effect_cons,Nat.mul_succ L (missed _ _ _ + 1),Nat.mul_succ L (missed _ _ _)]
    rw [Nat.mul_succ] at h₂
    omega

end VASS.Ordinary.Travel.Pricing.Tiles
