import Proofs.Upper.ReturnPrices.Bound
import Proofs.Upper.SelectionPart.Cost
import Proofs.Upper.ShiftOpening.Section

/-! FL. All price and stretch parameters can be absorbed by a single
uniform level-three selection coefficient. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Bounds

private def querySize (d P D : ℕ) :=
  Retain.pricedSize d P D + Fintype.card (Retain.Fee d P) + 1

private theorem query_bound : ∃ b, ∀ d P D, d ≤ D → P ≤ D →
    querySize d P D ≤ elementary b D := by
  obtain ⟨b, hb⟩ := Retain.priced_bound
  have h := (elementary_start (id : ℕ → ℕ)).elementary b
  obtain ⟨u, hu⟩ := (h.add h).add (.const 1)
  refine ⟨u, fun d P D hd hP => ?_⟩
  have hsize := hb d P D hd hP
  have hfee : Fintype.card (Retain.Fee d P) ≤ Retain.pricedSize d P D := by
    unfold Retain.pricedSize
    omega
  exact (Nat.add_le_add_right (Nat.add_le_add hsize (hfee.trans hsize)) 1).trans (hu D)

private theorem input_absorb (e b : ℕ) : ∃ q, ∀ D L, L ≤ elementary b D →
    selectionCost e 3 1 L ≤ selectionCost q 3 1 D := by
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨z, hz⟩ := (h.elementary b).add (.const e)
  refine ⟨e + (z + 1), fun D L hL => ?_⟩
  have h₀ : L + e ≤ elementary z D := (Nat.add_le_add_right hL e).trans (hz D)
  have h₁ := h₀.trans (selectionCost.pad (by decide : 2 ≤ 3) (le_refl 1) (Nat.le_succ z))
  unfold selectionCost at h₁ ⊢
  rw [Nat.add_mul, Function.iterate_add_apply]
  exact Budget.iter_both le_rfl le_rfl (h₁.trans
    (Budget.iter_both le_rfl le_rfl (Nat.add_le_add_left (Nat.le_add_left ..) _)))

private structure Input (e : ℕ) where
  d : ℕ
  P : ℕ
  D : ℕ
  C : ℕ
  dim : d ≤ D
  width : P ≤ D
  price : C ≤ selectionCost e 3 1 (querySize d P D)

theorem absorb (e : ℕ) : ∃ c, 1 ≤ c ∧ ∀ d P D C : ℕ, d ≤ D → P ≤ D →
    let L := Retain.pricedSize d P D + Fintype.card (Retain.Fee d P) + 1
    let A := Shift.cost d D 1 + 2
    let J := 2 * (d + 1) * ((d + 1) * L) + 1
    let G := 1 + 4 * d * A
    let K := 3 * C^4 * ((1 + C^4) * (d + 1 + 2 * J) + G)
    let B := 3 * A * (8 * K * (1 + d * A + d) + 2) * K * (1 + 3 * (1 + d * A + d))
    let N := (B + 1)^(2 * (d + 1))
    C ≤ selectionCost e 3 1 L →
      8 * (N + 1) * (N + 1 + d * D) + N + 3 ≤ selectionCost c 3 1 D := by
  obtain ⟨b, hb⟩ := query_bound
  obtain ⟨q, hq⟩ := input_absorb e b
  let s (x : Input e) := selectionCost q 3 1 x.D
  let F := elementaryFamily s
  have hs : Within F s := elementary_start s
  have hD : Within F (Input.D (e := e)) := hs.lower (fun x =>
    (Nat.le_add_right x.D q).trans (selectionCost.ge q 3 1 x.D))
  have hd : Within F (Input.d (e := e)) := hD.lower Input.dim
  have hl : Within F (fun x => querySize x.d x.P x.D) := (hD.elementary b).lower
    (fun x => hb x.d x.P x.D x.dim x.width)
  have hc : Within F (Input.C (e := e)) := hs.lower
    (fun x => x.price.trans (hq x.D _ (hb x.d x.P x.D x.dim x.width)))
  have h₁ : Within F (fun _ => 1) := .const 1
  have hd₁ := hd.add h₁
  have hminor : Within F (fun x => minorSize x.d x.D) :=
    (hd₁.mul (hD.add h₁)).pow hd
  have hA : Within F (fun x => Shift.cost x.d x.D 1 + 2) :=
    (h₁.add (hd.mul (hminor.mul h₁))).add (.const 2)
  have hJ := (((Within.const 2).mul hd₁).mul (hd₁.mul hl)).add h₁
  have hG := h₁.add (((Within.const 4).mul hd).mul hA)
  have hC4 := hc.pow (.const 4)
  have hK := ((Within.const 3).mul hC4).mul
    (((h₁.add hC4).mul (hd₁.add ((Within.const 2).mul hJ))).add hG)
  have hshape := (h₁.add (hd.mul hA)).add hd
  have hB := ((((Within.const 3).mul hA).mul
    ((((Within.const 8).mul hK).mul hshape).add (.const 2))).mul hK).mul
      (h₁.add ((Within.const 3).mul hshape))
  have hN := (hB.add h₁).pow ((Within.const 2).mul hd₁)
  have hN₁ := hN.add h₁
  obtain ⟨a, ha⟩ := ((((Within.const 8).mul hN₁).mul (hN₁.add (hd.mul hD))).add hN).add (.const 3)
  refine ⟨q + a + 2, by omega, ?_⟩
  intro d P D C hd hP
  dsimp only
  intro hC
  exact (ha ⟨d, P, D, C, hd, hP, hC⟩).trans
    (selectionCost.compose (by decide : 2 ≤ 3) (le_refl 1) le_rfl)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
