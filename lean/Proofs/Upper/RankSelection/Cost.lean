import Proofs.Upper.RankSelection.Rule

/-! Closure of a fixed number of level-three iterations. All
constants here are independent of the level of the outer call. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

open Budget Function

abbrev price (c X : ℕ) := selectionCost c 3 1 X

namespace price

theorem mono (hc : c ≤ f) (hL : L ≤ M) : price c L ≤ price f M :=
  selectionCost.mono hc le_rfl le_rfl hL

theorem base (c L : ℕ) : L ≤ price c L :=
  (Nat.le_add_right ..).trans (selectionCost.ge ..)

theorem pad (hc : c ≤ f) (hL : L ≤ M) : elementary c L ≤ price f M :=
  (elementary_mono _ hL).trans (selectionCost.pad (by decide) le_rfl hc)

theorem add (ha : X ≤ price c L) (hb : Y ≤ price c L) : X+Y ≤ price (c+1) L := by
  apply ((F_two_add ha hb).trans (F_index (by decide : 2 ≤ 3) _)).trans
  unfold price selectionCost
  rw [Nat.mul_one,Nat.mul_one,iterate_succ_apply']
  exact F_mono 3 (iter_both le_rfl le_rfl (by omega))

theorem mul (ha : X ≤ price c L) (hb : Y ≤ price c L) : X*Y ≤ price (c+1) L := by
  apply ((F_two_mul ha hb).trans (F_index (by decide : 2 ≤ 3) _)).trans
  unfold price selectionCost
  rw [Nat.mul_one,Nat.mul_one,iterate_succ_apply']
  exact F_mono 3 (iter_both le_rfl le_rfl (by omega))

theorem nested (hc : c+e+1 ≤ f) (hx : X ≤ price c L) : price e X ≤ price f L := by
  have h₁ := hx.trans (mono le_rfl (Nat.le_add_right L e))
  have h₂ : e ≤ price c (L+e) := (show e ≤ L+e+c by omega).trans (selectionCost.ge ..)
  have h := (F_two_add h₁ h₂).trans (F_index (by decide : 2 ≤ 3) _)
  have h₃ : X+e ≤ (F 3)^[c+1] (L+f) := by
    rw [iterate_succ_apply']
    apply h.trans
    unfold price selectionCost
    rw [Nat.mul_one]
    exact F_mono _ (iter_both le_rfl (by omega) (by omega))
  unfold price selectionCost
  rw [Nat.mul_one,Nat.mul_one]
  apply le_trans _ (iter_both (le_refl 3) (by omega : e+(c+1) ≤ f) (le_refl (L+f)))
  rw [iterate_add_apply]
  exact iter_both le_rfl le_rfl h₃

end price

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
