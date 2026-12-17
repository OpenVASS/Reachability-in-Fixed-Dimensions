import Proofs.Upper.SampledTravel.Absorb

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

theorem movement (hg : BoundUpdates S.graph D)
    (ha : Sample U x (List.ofFn W.moves) a M F) (t : Fin n) (i : Fin d) :
    |a t * W.moves t i| ≤ ∑ k, if W.date k = t then
        (D:ℝ) * (W.sample a k * (W.word k).length) else 0 := by
  rw [W.sample_row]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · have h := (W.fractions ha).1 k
    rw [abs_mul,abs_of_nonneg h,mul_left_comm (D:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (FL.movement_bound hg (accepted (W.actual.legal k)) i) h
  · simp

theorem coordinate (hg : BoundUpdates S.graph D)
    (ha : Sample U x (List.ofFn W.moves) a M F) (i : Fin d) :
    expense (discount W.moves a) i ≤ D * W.load a := by
  rw [expense,discount,List.map_ofFn,List.sum_ofFn,Finset.sum_apply]
  change (∑ t : Fin n, |a t * W.moves t i|) ≤ _
  refine (Finset.sum_le_sum (fun t _ => W.movement hg ha t i)).trans ?_
  rw [sum_dates,load,Finset.mul_sum]

theorem total_variation (hg : BoundUpdates S.graph D)
    (ha : Sample U x (List.ofFn W.moves) a M F) :
    travel Finset.univ (discount W.moves a) ≤ d * (D * W.load a) :=
  size_charge Finset.univ (g := expense (discount W.moves a)) (mul_nonneg (Nat.cast_nonneg _) (W.load_nonneg ha))
    (fun i _ => W.coordinate hg ha i)

end Schedule

theorem sampled_travel : SampledTravel := by
  intro d n P D L C K fi S T O x s W U a z M F hu ho hp hg ha hz q
  rcases n.eq_zero_or_pos with rfl | hn
  · have hs := (sq_nonneg _).trans W.error
    have hq : q = [] := by simp [q,discount]
    rw [hq]
    have h : travel Finset.univ ([] : List (Stock d)) = 0 := by simp [travel]
    rw [h]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (add_nonneg (add_nonneg ha.cap ha.fee) hs) (travel_nonneg _ _))
  · refine (W.total_variation hg ha).trans ?_
    have h := W.load_bound hn hu ho hp ha hz
    unfold variationFactor
    push_cast
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
