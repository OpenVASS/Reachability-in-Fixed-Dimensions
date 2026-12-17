import Statements.SampledTravel
import Proofs.Upper.DatedSchedule.Theorem

/-! The entry parameter bounds the length multiplier of the
encoding. The number of positions and size of the plan do not
enter the denominator. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping Travel.Pricing

variable {d n P D L H C E : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s M F : ℝ} {i : Fin d}
    {K : Type} [Fintype K] {f : Fin n → Stock d} {ρ : ℕ → Stock d}
    {a : ℕ → ℝ} {power : ℕ → ℕ} {W : Schedule S D L O T x s power K}

namespace Schedule
variable (W)

theorem load_nonneg (ha : Sample U x (List.ofFn W.moves) a M F) : 0 ≤ W.load a :=
  Finset.sum_nonneg fun k _ => mul_nonneg ((W.fractions ha).1 k) (Nat.cast_nonneg _)

theorem encoded_length (ha : Sample U x (List.ofFn W.moves) a M F) :
    W.sample a ⬝ᵥ Shorten.lengths W.terms ≤ (overhead L : ℝ) * W.load a := by
  unfold load dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((W.fractions ha).1 k)
  change ((W.query k).word.length:ℝ) ≤ _
  exact_mod_cast (W.encoded k).length

theorem denominator_pos (L : ℕ) (hc : 1 ≤ C) : 1 ≤ denominator L C :=
  Nat.mul_pos (Nat.mul_pos (by decide) hc) (Nat.add_pos_left Nat.one_pos _)

theorem precision (ha : Sample U x (List.ofFn W.moves) a M F) (hc : 1 ≤ C) :
    (C:ℝ) * ((W.sample a ⬝ᵥ Shorten.lengths W.terms) / denominator L C) ≤
      (1/8) * W.load a := by
  have h : (0:ℝ) < denominator L C := by exact_mod_cast denominator_pos L hc
  rw [← mul_div_assoc, div_le_iff₀ h]
  refine (mul_le_mul_of_nonneg_left (W.encoded_length ha) (Nat.cast_nonneg C)).trans ?_
  unfold denominator
  push_cast
  exact le_of_eq (by ring)

theorem absorb (d C : ℕ) {A B Z : ℝ}
    (hm : 0 ≤ M) (hf : 0 ≤ F) (hs : 0 ≤ s) (hz : 0 ≤ Z)
    (hg : 3/8 * A ≤ β + s) (he : C*B ≤ 1/8 * A)
    (hb : β ≤ C * (B + d * (F+2*s) + d * M + Z)) :
    A ≤ (wordFactor d C : ℝ) * (M+F+s+Z) := by
  have h : d * (F+2*s) + d * M + Z ≤ ((2:ℝ)*d+1) * (M+F+s+Z) := by
    linarith only [hm,hf,hs,mul_nonneg (Nat.cast_nonneg d) hm,
      mul_nonneg (Nat.cast_nonneg d) hf,mul_nonneg (Nat.cast_nonneg d) hz]
  unfold wordFactor
  push_cast
  linarith only [hm,hf,hz,hg,he,hb,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg C)]

theorem load_bound (W : Schedule S D L O T x s (pricePower C (denominator L C)) K)
    (hn : 0 < n) (hu : U ⊆ T) (ho : T ⊆ O)
    (hp : PricePlan (d+1) (d+1) d (Fintype.card (Tests d P)) L C)
    (ha : Sample U x (List.ofFn W.moves) a M F) (hz : FixedOff U n W.rate a z) :
    W.load a ≤ wordFactor d C * (M + F + s + travel (O \ U) [(discount W.moves a).sum]) := by
  obtain ⟨ha₁,ha₂⟩ := W.fractions ha
  exact absorb d C ha.cap ha.fee ((sq_nonneg _).trans W.error) (travel_nonneg _ _)
    ((W.gain _ ha₁ ha₂).trans (add_le_add le_rfl W.error)) (W.precision ha hp.1)
    (dated_schedule W U a z M F hn hu ho hp (denominator_pos L hp.1) ha hz)

end Schedule

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
