import Proofs.Upper.Exchange.Safe
import Proofs.Upper.Exchange.Exact

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n m k p q a b t L M N : ℕ} {d g : ℕ → ℤ} {h u v : Trace}
    {x y : Bool} {f : ℕ → ℕ}

theorem binary_choice : BinaryChoice := by
  intro n L d g hg
  choose high hh using fun x y => best x y d hg
  choose low hl using fun x y => best x y d
    (n := n) (g := loss) (L := 1) (fun _ _ => le_rfl)
  refine ⟨high,low,?_⟩
  intro h ht a b
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh _ _ _ ht rfl rfl
  obtain ⟨h₅,h₆,h₇,_⟩ := hl _ _ _ ht rfl rfl
  exact ⟨⟨h₁,h₂,h₃⟩,safe_top hg (hh _ _) h₁ h₂ h₃,h₄,⟨h₅,h₆,h₇⟩,
    cheap hg (hl _ _) h₅ h₆ h₇⟩

end VASS.Ordinary.Raw.Reward.Layers
