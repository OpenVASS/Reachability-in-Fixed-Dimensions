import Statements.TilePacking
import Proofs.Upper.TileEdits.Theorem

/-! Calculations with initial cuts, always excluding the right endpoint. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop} {X : Finset (Config d)}

theorem zero_effect : effect ([] : List (Arc d)) = 0 := funext effect_nil

theorem step_effect (a : Arc d) (w : List (Arc d)) :
    effect (a :: w) = a.change + effect w := funext (effect_cons a w)

theorem pair_effect (u v : List (Arc d)) :
    effect (u ++ v) = effect u + effect v := funext (effect_append u v)

theorem left_legal (h : Legal S x (u ++ v)) : Legal S x u := by
  rintro w z rfl
  exact h w (z ++ v) (List.append_assoc ..)

theorem right_legal (h : Legal S x (u ++ v)) : Legal S (x + effect u) v := by
  rintro w z rfl i hi
  have hg := h (u ++ w) z (List.append_assoc ..).symm i hi
  simpa only [Pi.add_apply,effect_append,add_assoc] using hg

theorem missed_append (good : Row d → Prop) (x : Row d) (u v : List (Arc d)) :
    missed good x (u ++ v) = missed good x u + missed good (x + effect u) v := by
  induction u generalizing x with
  | nil => simp [missed,zero_effect]
  | cons a u ih =>
    rw [List.cons_append,missed,missed,ih,step_effect,add_assoc,add_assoc]

theorem missed_le (good : Row d → Prop) (x : Row d) (w : List (Arc d)) :
    missed good x w ≤ w.length := by
  induction w generalizing x with
  | nil => simp [missed]
  | cons a w ih =>
    have := ih (x + a.change)
    rw [missed,List.length_cons]
    split <;> omega

theorem missed_mono (he : ∀ u a v, w = u ++ a::v →
    ok (x + effect u) → good (x + effect u)) :
    missed good x w ≤ missed ok x w := by
  induction w generalizing x with
  | nil => simp [missed]
  | cons a w ih =>
    have h : ok x → good x := by simpa [zero_effect] using he [] a w rfl
    rw [missed,missed]
    refine Nat.add_le_add (by split_ifs <;> first | omega | contradiction | tauto) (ih ?_)
    intro u b v hu
    simpa only [step_effect,add_assoc] using he (a :: u) b v (by simp [hu])

theorem small_project (hs : small S m x) (p : ℕ) (i : Fin d) :
    (project S p x).stock i ≤ m := by
  simp only [project]
  split
  · next hi =>
    have := hs i hi
    omega
  exact Nat.zero_le _

theorem marked_return (hw : Walk G p u r) (hl : Legal S x (u ++ v))
    (he : project S r (x + effect u) = project S p x) : Return G S S x p u := by
  have hr : r = p := congrArg Config.pc he
  subst r
  refine ⟨hw,left_legal hl,fun i hi => ?_⟩
  have h₁ := marked_stock (right_legal hl) p i hi
  rw [he,marked_stock (left_legal hl) p i hi,Pi.add_apply] at h₁
  omega

theorem marked_valid (h : Return G S S x p w) (hn : w ≠ [])
    (hs : small S m x) (hl : w.length ≤ b) :
    Pattern.Valid G S m b ⟨project S p x,w⟩ := by
  refine ⟨small_project hs _,by simpa using hl,w,hn,rfl,h.trace,?_,h.zero⟩
  exact h.legal.increase fun i hi => (marked_stock h.legal p i hi).symm.le

@[simp] theorem covered_add (s t : Multiset (Pattern d)) :
    covered (s+t) = covered s + covered t := by simp [covered]

@[simp] theorem covered_zero : covered (0 : Multiset (Pattern d)) = 0 := by simp [covered]

@[simp] theorem covered_single (e : Pattern d) : covered {e} = e.letters.card := by simp [covered]

theorem Packed.le (h : Packed G S p x w q s) : covered s ≤ w.length := by
  simpa [covered] using Multiset.card_le_card h.part

end VASS.Ordinary.Travel.Pricing.Tiles
