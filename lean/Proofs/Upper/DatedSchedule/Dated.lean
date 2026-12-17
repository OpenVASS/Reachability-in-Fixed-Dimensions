import Proofs.Upper.DatedSchedule.Balance
import Proofs.Upper.DatedPrices.Theorem

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping Travel.Pricing

variable {d n P D L H C E : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s M F : ℝ} {i : Fin d}
    {K : Type} [Fintype K] {f : Fin n → Stock d} {ρ : ℕ → Stock d}
    {a : ℕ → ℝ} {power : ℕ → ℕ} {W : Schedule S D L O T x s power K}

namespace Schedule

theorem dated (W : Schedule S D L O T x s (pricePower C E) K)
    (hn : 0 < n) (ha : Sample U x (List.ofFn W.moves) a M F)
    {B : Timeline.Account (Fin d)} (hb : B.Ordered n)
    (he : ∀ t < n, 0 < a t → B.rate t = W.rate t) :
    Pricing.Dated B n (fun k => (W.date k).val) W.terms (W.sample a)
      (Pricing.Data.initial (d+1) d L C E W.size) 1 := by
  refine ⟨hn,hb,?_,le_rfl,zero_le_one,(W.fractions ha).1,fun k => .inl (W.date k).isLt,
    fun k => (W.encoded k).ready,fun k => (W.encoded k).limited,?_,W.small,?_,
    fun k _ => W.test k⟩
  · change Fintype.card (Fin d) < d+1
    simp
  · intro k
    change (W.query k).guard.card ≤ d+1
    exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  · intro k hk
    have hk' : a (W.date k) ≠ 0 := left_ne_zero_of_mul hk
    exact (he _ (W.date k).isLt ((ha.weights _ (by simp)).1.lt_of_ne hk'.symm)).symm

theorem size_charge (U : Finset (Fin d)) {g : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ i ∈ U, g i ≤ c) : (∑ i ∈ U, g i) ≤ (d:ℝ)*c := by
  have hu := (Finset.card_le_univ U).trans (Fintype.card_fin _).le
  refine (Finset.sum_le_sum hg).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hc

theorem lengths_nn (W : Schedule S D L O T x s power K)
    (ha : Sample U x (List.ofFn W.moves) a M F) :
    0 ≤ W.sample a ⬝ᵥ Shorten.lengths W.terms :=
  Finset.sum_nonneg fun k _ => mul_nonneg ((W.fractions ha).1 k) (Nat.cast_nonneg _)

end Schedule

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
