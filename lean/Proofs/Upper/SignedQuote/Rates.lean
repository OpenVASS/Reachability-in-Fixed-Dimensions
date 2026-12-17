import Statements.SignedQuote
import Proofs.Upper.SignedSubstitutes.Theorem
import Proofs.Upper.WeightedFilter.Theorem

/-! Separate signed endpoint prices from the nonnegative
fee offset. The negative of a decreasing quote is increasing. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping

variable {d n P D a b L h k B M : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s : ℝ} {i : Fin d} {l : Fin n}
    {K H : Type} [Fintype K] [Fintype H]
    {t : K → Fin n} {w : K → List (Arc d)} {μ ν : K → ℝ}
    {e : K → Timeline.Step n (Fin d) (Charges d P)}
    {f : Fin n → Stock d} {u : List (Arc d)} {Q : Quote (Fin d) (Charges d P)}
open Travel.Pricing
variable {C : Pricing.Query (d+1) (Tests d P)} {r : ℕ} {y₀ : List (Arc (d+1))}
    {N : ℕ} {b₀ : ℝ} {Z : K → Pricing.Query (d+1) (Tests d P)}
    {σ : K → ℝ} {p₀ : ℕ → Stock d}

noncomputable def feeRates (Q : Quote (Fin d) (Charges d P)) (j : Fee d P) :=
  Q.fee (.inl j)

noncomputable def raw (Q : Quote (Fin d) (Charges d P))
    (T : Finset (Fin d)) (t : ℕ) (i : Fin d) :=
  Q.fee (.inr (.inl i)) - Q.fee (.inr (.inr i)) - mask T (Q.rate t) i

noncomputable def rates (Q : Quote (Fin d) (Charges d P))
    (T : Finset (Fin d)) (b₀ : ℝ) (t : ℕ) (i : Fin d) :=
  raw Q T t i / (2*b₀)

noncomputable def offset (Q : Quote (Fin d) (Charges d P)) (S : Positions d n P)
    (b₀ : ℝ) (u : List (Arc d)) := FL.offset S (feeRates Q) u / (2*b₀)

theorem mask_pair (ht : T ⊆ O) (x y : Stock d) :
    mask T x ⬝ᵥ mask O y = x ⬝ᵥ mask T y := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · rw [mask_at,mask_at,mask_at,if_pos hi,if_pos (ht hi),if_pos hi]
  simp [mask_at,hi]

theorem raw_identity (ht : T ⊆ O) (Q : Quote (Fin d) (Charges d P))
    (S : Positions d n P) (l : Fin n) (u : List (Arc d)) :
    raw Q T l ⬝ᵥ mask O (liftRow (effect u)) + FL.offset S (feeRates Q) u =
      -Q.profit (option S O T l u) := by
  have h := mask_pair ht (Q.rate l) (liftRow (effect u))
  simp only [Quote.profit,option,charges,raw,feeRates,FL.offset,dotProduct,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,List.sum_singleton,
    sub_mul,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib] at *
  linarith only [h]

theorem pair_value (ht : T ⊆ O) (hb : 0 < b₀) (Q : Quote (Fin d) (Charges d P))
    (S : Positions d n P) (l : Fin n) (u : List (Arc d)) :
    2*b₀ * (rates Q T b₀ l ⬝ᵥ mask O (liftRow (effect u)) + offset Q S b₀ u) =
      -Q.profit (option S O T l u) := by
  have h : 2*b₀ ≠ 0 := by positivity
  rw [← raw_identity ht,mul_add,offset,mul_div_cancel₀ _ h]
  congr 1
  unfold dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [rates,← mul_assoc,mul_div_cancel₀ _ h]

theorem rates_increasing (Q : Quote (Fin d) (Charges d P)) (T : Finset (Fin d))
    (hb : 0 < b₀) : Monotone (rates Q T b₀) := by
  intro j k h i
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_sub le_rfl
  rw [mask_at,mask_at]
  split
  · exact Q.decreasing h i
  exact le_rfl

theorem rates_outside (Q : Quote (Fin d) (Charges d P)) (b₀ : ℝ)
    (hi : i ∉ T) (t : ℕ) : rates Q T b₀ t i = rates Q T b₀ (t+1) i := by
  simp [rates,raw,mask_at,hi]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
