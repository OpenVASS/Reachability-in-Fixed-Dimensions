import Proofs.Upper.GapReserve.Band

/-! The number of bands is at most the dimension plus one. The
elementary factor is independent of the requested multiple of travel. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L u t n m : ℕ} {A B : ℝ} {b : Stock d}


namespace Reserve

def factor (d L : ℕ) := (2 * Shift.cost d L 1 + 1)^(d+1) * 4

theorem budget : ∃ c, ∀ d L, factor d L ≤ elementary c (d+L) := by
  let f (p : ℕ × ℕ) := p.1 + p.2
  have h := elementary_start f
  have hd : Bounds.Within (elementaryFamily f) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  have hl : Bounds.Within (elementaryFamily f) Prod.snd := h.lower fun _ => Nat.le_add_left ..
  have hm := ((hd.add (.const 1)).mul (hl.add (.const 1))).pow hd
  have hone : Bounds.Within (elementaryFamily f) (fun _ => 1) := .const 1
  have hc := hone.add (hd.mul (hm.mul hone))
  have hk := ((Bounds.Within.const 2).mul hc).add hone
  obtain ⟨c,hc⟩ := (hk.pow (hd.add hone)).mul (.const 4)
  exact ⟨c,fun d L => hc (d,L)⟩

theorem choose (hs : SmallSpace H L) (hr : R ⊆ T) (hx : x ∈ silentSpace H W)
    (hp : Paid T x p) (hu : 1 ≤ u)
    (ho : ∀ i ∈ T \ R, ((factor d L * u : ℕ) : ℝ) * travel T p ≤ x i) :
    ∃ S ⊆ R, ∃ b, Held (silentSpace H W) T S (4*u) x p b ∧
      ∀ i ∈ T \ S, x i ≤ 4 * b i ∧ x i ≤ 4 * (x i - b i) := by
  let m := 2 * Shift.cost d L 1 + 1
  let A := ((4*u : ℕ) : ℝ) * travel T p
  have hm : 1 ≤ m := Nat.succ_pos _
  have hd : R.card+1 ≤ d+1 := Nat.succ_le_succ
    (R.card_le_univ.trans (Fintype.card_fin _).le)
  have ha : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (travel_nonneg _ _)
  have ho' (i) (hi : i ∈ T \ R) : (m : ℝ)^(R.card+1) * A ≤ x i := by
    apply le_trans _ (ho i hi)
    unfold A
    rw [← mul_assoc,← Nat.cast_pow,← Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (travel_nonneg _ _)
    apply Nat.cast_le.mpr
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right u (Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right hm hd))
  obtain ⟨S,hS,B,hb,hi,hl⟩ := band x T R hm ha ho'
  obtain ⟨b,hb',he⟩ := split hs (hS.trans hr) hx hp (ha.trans hb) hi hl
  have hh (i) (h : i ∈ T \ S) : A ≤ x i :=
    hb.trans ((le_mul_of_one_le_left (ha.trans hb)
      (show (1 : ℝ) ≤ m by exact_mod_cast hm)).trans (hl i h))
  exact ⟨S,hS,b,held hu hx hp hb' hh he,he⟩

end Reserve

theorem gap_reserve : GapReserve := by
  obtain ⟨c,hc⟩ := Reserve.budget
  refine ⟨c,?_⟩
  intro d L u H W T R x p hs hr hx hp hu ho
  have hl := Nat.mul_le_mul_right u ((hc d L).trans (Nat.le_succ _))
  obtain ⟨S,hS,b,hb,_⟩ := Reserve.choose hs hr hx hp hu
    (fun _ hi => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
      (travel_nonneg _ _)).trans (ho _ hi))
  exact ⟨S,hS,b,hb⟩

end VASS.Ordinary.Raw.Terminal.Redemption
