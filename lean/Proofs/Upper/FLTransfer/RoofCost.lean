import Proofs.Upper.Axes.Budget
import Proofs.Upper.SelectionPart.Cost
import Proofs.Upper.ShiftOpening.Section

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Bounds Linear

theorem roof_cost (e : ℕ) :
    ∃ c, ∀ d D, d ≤ D →
      let A := Shift.cost d D 1
      let K := selectionCost e 3 1 D
      K * (3 * (d * (2 * A + 1)) + 1 + 2 * d * A) ≤ selectionCost c 3 1 D := by
  let X := {p : ℕ × ℕ // p.1 ≤ p.2}
  let K (p : X) := selectionCost e 3 1 p.val.2
  let F := elementaryFamily K
  have hK : Within F K := elementary_start K
  have hD : Within F (fun p : X => p.val.2) :=
    hK.lower fun p => (Nat.le_add_right _ _).trans (selectionCost.ge e 3 1 p.val.2)
  have hd : Within F (fun p : X => p.val.1) := hD.lower fun p => p.property
  have hOne : Within F (fun _ => 1) := .const 1
  have hTwo : Within F (fun _ => 2) := .const 2
  have hminor : Within F (fun p : X => minorSize p.val.1 p.val.2) :=
    ((hd.add hOne).mul (hD.add hOne)).pow hd
  have hA : Within F (fun p : X => Shift.cost p.val.1 p.val.2 1) :=
    hOne.add (hd.mul (hminor.mul hOne))
  have hsegments := (Within.const 3).mul (hd.mul ((hTwo.mul hA).add hOne))
  have hends := (hTwo.mul hd).mul hA
  obtain ⟨a, ha⟩ := hK.mul ((hsegments.add hOne).add hends)
  refine ⟨e + a + 2, fun d D hd => ?_⟩
  exact (ha ⟨(d, D), hd⟩).trans
    (selectionCost.compose (by decide : 2 ≤ 3) (le_refl 1) le_rfl)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
