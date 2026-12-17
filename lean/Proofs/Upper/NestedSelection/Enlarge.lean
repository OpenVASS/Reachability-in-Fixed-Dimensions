import Proofs.Upper.NestedWindows.Theorem
import Proofs.Upper.FreeSelection.Cost

/-! Only the last local update has to pay for elementary processing
of the final sites. Earlier levels need no repeated surcharges. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d r j k c f g L M U h p q z a b t s x y l i n N K B : ℕ}
    {P Q W : ℕ → ℕ → Prop} {R : ℕ → ℕ}

namespace NestedWindows

theorem enlarge (hP : NestedWindows d c r k L h P) (hr : 2 ≤ r)
    (hc : c+b+2 ≤ f) (hs : Stable Q)
    (ht : ∀ m M H, L ≤ m → H ≤ h → elementary b m ≤ M → P m H → Q M H) :
    NestedWindows d f r k L h Q := by
  induction r using Nat.strong_induction_on generalizing k L h with
  | h r ih =>
    apply (step hr).mpr
    intro R p q z hR hq hw
    obtain ⟨u,v,hu,hv⟩ := (step hr).mp hP R p q z hR hq hw
    refine ⟨u,v,hu,?_⟩
    let A := selectionCost c r 1 (L+R u)
    let B := selectionCost f r 1 (L+R u)
    have ha : L ≤ A := budget ..
    have hb : R v ≤ h := (hR hu.2.1).trans hq
    have he : A ≤ B := selectionCost.mono (by omega) le_rfl le_rfl le_rfl
    by_cases htwo : r = 2
    · have hi : r-1 = 1 := by omega
      rw [hi,one] at hv ⊢
      exact ht A B _ ha hb (selectionCost.compose hr le_rfl hc) hv
    have h₀ : 2 ≤ r-1 := by omega
    have hh := ih (r-1) (by omega) hv h₀
      (fun m M H hl hh => ht m M H (ha.trans hl) (hh.trans hb))
    exact hh.relax hs le_rfl (Nat.mul_le_mul_left _ he) he le_rfl

end NestedWindows

end VASS.Ordinary.Raw.Terminal
