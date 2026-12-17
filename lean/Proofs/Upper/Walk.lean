import Statements.Ordinary
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Concatenation, cutting and relabelling of genuine runs. -/

namespace VASS.Ordinary

variable {d e : ℕ} {G H : List (Arc d)} {x y z : Config d} {a : Arc d} {u v : List (Arc d)}

theorem Config.eq {x y : Config d} (h : x.pc = y.pc) (g : ∀ i, x.stock i = y.stock i) :
    x = y := by
  cases x; cases y
  exact congrArg₂ Config.mk h (funext g)

theorem Arc.Fires.unique (h : a.Fires x y) (g : a.Fires x z) : y = z :=
  Config.eq (h.2.1.trans g.2.1.symm)
    fun i => Int.ofNat_inj.mp ((h.2.2 i).trans (g.2.2 i).symm)

theorem Run.single (ha : a ∈ G) (h : a.Fires x y) : Run G x [a] y :=
  .cons ha h (.nil _)

theorem Run.append (h : Run G x u y) (g : Run G y v z) : Run G x (u ++ v) z := by
  induction h with
  | nil => exact g
  | cons ha hf _ ih => exact .cons ha hf (ih g)

theorem Run.cut (h : Run G x (u ++ v) z) : ∃ y, Run G x u y ∧ Run G y v z := by
  induction u generalizing x with
  | nil => exact ⟨_,.nil _,h⟩
  | cons a u ih =>
    cases h with
    | cons ha hf h =>
      obtain ⟨y,h₁,h₂⟩ := ih h
      exact ⟨y,.cons ha hf h₁,h₂⟩

theorem Run.mono (h : Run G x u y) (hg : G ⊆ H) : Run H x u y := by
  induction h with
  | nil => exact .nil _
  | cons ha hf _ ih => exact .cons (hg ha) hf ih

theorem Run.subset (h : Run G x u y) : u ⊆ G := by
  induction h with
  | nil => simp
  | cons ha _ _ ih => exact List.cons_subset.mpr ⟨ha,ih⟩

theorem Run.map {H : List (Arc e)} (h : Run G x u y)
    (f : Config d → Config e) (g : Arc d → Arc e)
    (hg : ∀ b ∈ G, g b ∈ H)
    (hf : ∀ ⦃b⦄, b ∈ G → ∀ ⦃s t⦄, Arc.Fires b s t → Arc.Fires (g b) (f s) (f t)) :
    Run H (f x) (u.map g) (f y) := by
  induction h with
  | nil => exact .nil _
  | cons ha h _ ih => exact .cons (hg _ ha) (hf ha h) ih

theorem Short.mono {A : Instance d} {n m : ℕ} (h : Short A n) (he : n ≤ m) : Short A m := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨w,hw,e.trans he⟩

theorem Short.reachable {A : Instance d} {n : ℕ} (h : Short A n) : Reachable A := by
  obtain ⟨w,hw,_⟩ := h
  exact ⟨w,hw⟩

theorem Run.stock_le (h : Run G x u y) (i : Fin d) (b : ℕ)
    (hb : ∀ a ∈ G, (a.change i).natAbs ≤ b) :
    y.stock i ≤ x.stock i + u.length * b := by
  induction h with
  | nil => simp
  | @cons x y z a w ha hf _ ih =>
    have := hb a ha
    have := hf.2.2 i
    rw [List.length_cons,Nat.succ_mul]
    omega

end VASS.Ordinary
