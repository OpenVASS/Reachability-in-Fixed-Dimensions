import Statements.MassRank
import Proofs.Upper.ShiftOpening.Section
import Proofs.Upper.TestRedemption.Projection
import Proofs.Upper.OmitTests.Mass

/-! Normalize the stock on a determining set, lift the restriction, and
then use uniqueness on the larger set. The waiting coordinates stay zero. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {W : Finset (Fin d)} {L : ℕ}

theorem Determines.bound (hd : Determines (silentSpace H W) R T)
    (hs : SmallSpace H L) (hx : x ∈ silentSpace H W) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i ∈ R, |x i| ≤ B) (i : Fin d) (hi : i ∈ T) :
    |x i| ≤ (Shift.cost d L 1 : ℝ) * B := by
  rcases hb.eq_or_lt with e | e
  · subst B
    have he (j) (hj : j ∈ R) : x j = (0 : Stock d) j := abs_nonpos_iff.mp (h j hj)
    rw [hd x hx 0 (Submodule.zero_mem _) he i hi,Pi.zero_apply,abs_zero,mul_zero]
  let y := B⁻¹ • x
  have hy : y ∈ silentSpace H W := Submodule.smul_mem _ _ hx
  have hm : ∀ j ∈ W ∪ R, |y j| ≤ ((1 : ℕ) : ℝ) := by
    intro j hj
    rw [Nat.cast_one]
    rcases Finset.mem_union.mp hj with hw | hr
    · simp [hy.2 _ hw]
    · rw [show y j = B⁻¹ * x j by rfl,abs_mul,abs_inv,abs_of_pos e,inv_mul_eq_div]
      exact (div_le_one e).mpr (h j hr)
  obtain ⟨z,hz,he,hh⟩ := Shift.section_of_small hs hy.1 hm
  have hzy (j) (hj : j ∈ W ∪ R) : z j = y j := by
    simpa [mask_apply,hj] using congrFun he j
  have hz' : z ∈ silentSpace H W := ⟨hz,fun j hj =>
    (hzy j (Finset.mem_union_left _ hj)).trans (hy.2 j hj)⟩
  have hf := hh i
  rw [hd z hz' y hy (fun j hj => hzy j (Finset.mem_union_right _ hj)) i hi,
    show y i = B⁻¹ * x i by rfl,abs_mul,abs_inv,abs_of_pos e,inv_mul_eq_div] at hf
  exact (div_le_iff₀ e).mp hf

theorem mass_rank : MassRank := by
  let f (p : ℕ × ℕ) := p.1 + p.2
  have h := elementary_start f
  have hd : Bounds.Within (elementaryFamily f) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  have hl : Bounds.Within (elementaryFamily f) Prod.snd := h.lower fun _ => Nat.le_add_left ..
  have hm := ((hd.add (.const 1)).mul (hl.add (.const 1))).pow hd
  have hone : Bounds.Within (elementaryFamily f) (fun _ => 1) := .const 1
  obtain ⟨c,hc⟩ := hd.mul (hone.add (hd.mul (hm.mul hone)))
  refine ⟨c,?_⟩
  intro d L H W T R x hs hr hx hp he
  have hR : ∀ i ∈ R, 0 ≤ x i := fun i hi => hp _ (hr hi)
  have hn := mass_nonneg hR
  have hk (i) (hi : i ∈ T) : x i ≤ (Shift.cost d L 1 : ℝ) * mass R x :=
    (le_abs_self _).trans (((rank_iff hr).mp he).bound hs hx hn
      (fun j hj => by rw [abs_of_nonneg (hR _ hj)];exact le_mass hj hR) i hi)
  have hv : T.card ≤ d := (T.card_le_univ).trans (Fintype.card_fin _).le
  have ht : T.card * Shift.cost d L 1 ≤ elementary c (d+L) :=
    (Nat.mul_le_mul_right _ hv).trans (hc (d,L))
  calc
    mass T x ≤ ∑ _ ∈ T, (Shift.cost d L 1 : ℝ) * mass R x := Finset.sum_le_sum hk
    _ = ((T.card * Shift.cost d L 1 : ℕ) : ℝ) * mass R x := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hn

end VASS.Ordinary.Raw.Terminal.Redemption
