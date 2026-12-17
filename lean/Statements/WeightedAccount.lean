import Statements.PriceSchedules

/-! Account for a fractional list at each cut. The same
fractions weight incoming stock, movement and outgoing stock
at a position. Changes in the weight are charged at the shared
cut. A rate may be made constant off U if it already agrees
with the constant wherever the weight is positive. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Linear.Grouping Retain

variable {d n P : ℕ}

noncomputable def toll (U : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (a : ℕ → ℝ) :=
  ∑ t ∈ Finset.range p.length, |a t - a (t+1)| * levelAt U x p (t+1)

structure Sample (U : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (a : ℕ → ℝ) (M F : ℝ) : Prop where
  cap : 0 ≤ M
  fee : 0 ≤ F
  weights : ∀ t < p.length, 0 ≤ a t ∧ a t ≤ 1
  inputs : ∀ t < p.length, a t * levelAt U x p t ≤ M
  outputs : ∀ t < p.length, a t * levelAt U x p (t+1) ≤ M
  seams : toll U x p a ≤ F

def FixedOff (U : Finset (Fin d)) (n : ℕ) (ρ : ℕ → Stock d) (a : ℕ → ℝ) (z : Stock d) :=
  ∀ t < n, 0 < a t → ∀ i ∉ U, ρ t i = z i

noncomputable def book (U : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (ρ : ℕ → Stock d) (a : ℕ → ℝ) (z : Stock d) : Timeline.Account (Fin d) where
  input t := a t • mask U (x+(p.take t).sum)
  output t := a t • mask U (x+(p.take (t+1)).sum)
  rate t i := if i ∈ U then ρ t i else z i

def WeightedAccount : Prop :=
  ∀ {d n : ℕ} (T U : Finset (Fin d)) (x : Stock d) (f : Fin n → Stock d)
    (ρ : ℕ → Stock d) (a : ℕ → ℝ) (z : Stock d) (M F δ s : ℝ),
    let p := List.ofFn f
    let B := book U x p ρ a z
    U ⊆ T → Ledger.Paid T x p → PricesAt T x f ρ δ → 0 < δ → ((n:ℝ)+1)*δ ≤ s →
    Sample U x p a M F → FixedOff U n ρ a z →
    B.Ordered n ∧ B.Capped n (fun _ => M) ∧
      (∀ t < n, 0 < a t → B.rate t = ρ t) ∧
      (∀ i ∉ U, ∀ t, B.rate t i = B.rate (t+1) i) ∧
      ∀ i ∈ U, (∑ t ∈ Finset.range (n-1), B.seam t i) ≤ F+2*s

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
