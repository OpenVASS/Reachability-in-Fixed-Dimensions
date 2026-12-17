import Statements.NestedWindows
import Proofs.Upper.SelectionPart.Cost
import Proofs.Upper.Accounting.Gap

/-! A request uses only lower heights for costs, and only upper
heights for promises. Keep both inequalities at every depth. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d r j k c f g L M U h p q z a b t s x y l i n N K B : ℕ}
    {P Q W : ℕ → ℕ → Prop} {R : ℕ → ℕ}

namespace NestedWindows

theorem one : NestedWindows d c 1 k L h P ↔ P L h := by rw [NestedWindows]

theorem step (hr : 2 ≤ r) :
    NestedWindows d c r k L h P ↔
    ∀ (R : ℕ → ℕ) (p q z : ℕ), Monotone R → R q ≤ h →
      p + Scan.width d (k+z) ≤ q →
      ∃ u v, WindowLeft d p q z u v ∧
        let M := selectionCost c r 1 (L+R u)
        NestedWindows d c (r-1) (k*M) M (R v) P := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [NestedWindows]
  rfl

theorem budget (L c r v : ℕ) : L ≤ selectionCost c r 1 (L+v) :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..))

theorem map (hP : NestedWindows d c r k L h P)
    (f : ∀ M H, L ≤ M → H ≤ h → P M H → Q M H) :
    NestedWindows d c r k L h Q := by
  induction r generalizing L h k with
  | zero => rw [NestedWindows] at *;exact f _ _ le_rfl le_rfl hP
  | succ r ih =>
    cases r with
    | zero => exact one.mpr (f _ _ le_rfl le_rfl (one.mp hP))
    | succ r =>
      rw [NestedWindows] at hP ⊢
      intro R p q z hR hq hw
      obtain ⟨u,v,hu,hv⟩ := hP R p q z hR hq hw
      exact ⟨u,v,hu,ih hv (fun _ _ h₁ h₂ =>
        f _ _ ((budget ..).trans h₁) (h₂.trans ((hR hu.2.1).trans hq)))⟩

theorem relax (hP : NestedWindows d c r k L h P) (hp : Stable P)
    (hc : c ≤ f) (hk : k ≤ l) (hL : L ≤ M) (hh : U ≤ h) :
    NestedWindows d f r l M U P := by
  induction r generalizing k l L M h U with
  | zero => rw [NestedWindows] at hP ⊢;exact hp hL hh hP
  | succ r ih =>
    cases r with
    | zero => exact one.mpr (hp hL hh (one.mp hP))
    | succ r =>
      rw [NestedWindows] at hP ⊢
      intro R p q z hR hq hw
      obtain ⟨u,v,hu,hv⟩ := hP R p q z hR (hq.trans hh)
        ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) _).trans hw)
      have he := selectionCost.mono hc (le_refl (r+2)) (le_refl 1) (Nat.add_le_add_right hL (R u))
      exact ⟨u,v,hu,ih hv (Nat.mul_le_mul hk he) he le_rfl⟩

theorem fixed (hp : Stable P) (hx : P L h) : NestedWindows d c r k L h P := by
  induction r generalizing k L h with
  | zero => rw [NestedWindows];exact hx
  | succ r ih =>
    cases r with
    | zero => exact one.mpr hx
    | succ r =>
      rw [NestedWindows]
      intro R p q z _ hq hw
      exact ⟨p,q,⟨le_rfl,le_rfl,(Nat.add_le_add_left
        (Scan.width_mono d (Nat.le_add_left ..)) _).trans hw⟩,ih (hp (budget ..) hq hx)⟩

end NestedWindows
end VASS.Ordinary.Raw.Terminal
