import Proofs.Upper.RankThreeFloor.Omit

/-! Bound both the number of pieces and their total test count in
the entry data. This is a fixed iteration count at level three. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain Redemption Linear.Ledger

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}
    {l u v w : List (Arc d)} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
    {α β : Config d} {m₁ m₂ : List (Stock d)} {k₁ k₂ n₁ n₂ : ℕ} {ν : ℕ → ℕ}

namespace Piece
open Bounds

def drops (u d L F : ℕ) := 2*(elementary u (d+L)+1)*F+1

theorem floor_cost (a e u g : ℕ) :
    ∃ c, a ≤ c ∧ ∀ d L, d ≤ L →
      let n := drops u d L (selectionCost e 3 1 L)
      let X := selectionCost c 3 1 L
      n ≤ X ∧ n * elementary g L ≤ X := by
  have h := elementary_start (id : ℕ → ℕ)
  have b := ((Within.const 2).mul (((h.add h).elementary u).add (.const 1))).mul h
  have t := b.add (.const 1)
  obtain ⟨w,hw⟩ := t.add (t.mul (h.elementary g))
  refine ⟨a+(e+w+2),Nat.le_add_right ..,?_⟩
  intro d L hd n X
  let F := selectionCost e 3 1 L
  have hl : L ≤ F := (Nat.le_add_right ..).trans (selectionCost.ge ..)
  have hn : n ≤ drops u F F F :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (elementary_mono u (Nat.add_le_add (hd.trans hl) hl)) _))) _
  have h₁ : drops u F F F + drops u F F F * elementary g F ≤ elementary w F := hw _
  have h₂ : elementary w F ≤ X := selectionCost.compose (by decide) le_rfl (Nat.le_add_left ..)
  exact ⟨hn.trans ((Nat.le_add_right ..).trans (h₁.trans h₂)),
    (Nat.mul_le_mul hn (elementary_mono g hl)).trans ((Nat.le_add_left ..).trans (h₁.trans h₂))⟩

end Piece

end VASS.Ordinary.Raw.Terminal.Outer
