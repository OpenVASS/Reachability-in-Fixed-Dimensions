import Proofs.Upper.PlanarPiece.Counted

/-! The product size may be linear in a tested height. Absorb that
factor before the local iteration. The number of tested heights
does not use it. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}

namespace Piece
open Budget Function Bounds

theorem cost (a : ℕ) :
    ∃ f, ∀ d L r s T U V X, d ≤ L → L ≤ X → 2 ≤ r → T ≤ U → V ≤ (T+1)*X →
      let M := selectionCost f r 1 (X+s+U)
      selectionCost a r 1 (X+(L+V)+s+U) ≤ M ∧ L + visitCap d L L ≤ M ∧ 1 ≤ M := by
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := ((h.add h).add ((h.add (.const 1)).mul h)).add (.const a)
  obtain ⟨w,hw⟩ := visit_cones
  let f := a+b+w+1
  refine ⟨f,?_⟩
  intro d L r s T U V X hd hl hr ht hv M
  let Y := X+s+U
  have ha : selectionCost a r 1 (X+(L+V)+s+U) ≤ selectionCost (a+b) r 1 Y := by
    have h₁ : (T+1)*X ≤ (Y+1)*Y := Nat.mul_le_mul (by unfold Y;omega) (by unfold Y;omega)
    have h₂ : Y+Y+(Y+1)*Y+a ≤ elementary b Y := hb _
    unfold selectionCost
    rw [Nat.mul_one,Nat.mul_one,iterate_add_apply]
    exact iter_both le_rfl le_rfl (le_trans (le_trans
      (by unfold Y at *;omega) h₂) (iter_both hr le_rfl (by omega)))
  have h₃ : L + visitCap d L L ≤ elementary w (d+L) :=
    (Nat.add_le_add_right (Nat.le_add_left ..) _).trans (hw d L).2.1
  refine ⟨ha.trans (selectionCost.mono (by unfold f;omega) le_rfl le_rfl le_rfl),
    h₃.trans ((selectionCost.pad hr le_rfl (le_refl w)).trans
      ((selectionCost.doubled hr (by omega : d+L ≤ (X+s+U)+(X+s+U))).trans
        (selectionCost.mono (by unfold f;omega) le_rfl le_rfl le_rfl))),?_⟩
  exact (show 1 ≤ X+s+U+f by unfold f;omega).trans (selectionCost.ge ..)

theorem count (g h : ℕ) :
    ∃ k, ∀ L, max (elementary g L+1) (elementary h L) + 1 ≤ elementary k L := by
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨k,hk⟩ := (((e.elementary g).add (.const 1)).add (e.elementary h)).add (.const 1)
  exact ⟨k,fun L => le_trans (show _ ≤ elementary g L + 1 + elementary h L + 1 by omega) (hk _)⟩

end Piece
end VASS.Ordinary.Raw.Terminal.Outer
