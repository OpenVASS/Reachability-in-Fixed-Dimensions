import Statements.FLPricesRecords
import Proofs.Upper.FLPrices.Recover
import Proofs.Upper.PriceFrame.Theorem

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords

open Finset Linear Matrix Travel Travel.Pricing
open scoped Classical

variable {d dQuery n : ℕ} {J K : Type} {A : Data}
  (r : PriceRecords d dQuery n J K)

def maskedCopy (i : Fin d) : Fin d → ℤ :=
  if i ∈ r.sites then (Frame.full (Fin d)).gen i else 0

noncomputable def track : Pricing.Track dQuery (Fin d) J K (Fin d) := fun t =>
  { term k := if r.active t k then r.pricedTerm t k else ⟨r.query k, r.map k, 0, 0⟩
    frame _ := Frame.full (Fin d)
    copy k := if r.active t k then r.maskedCopy else 0
    weight k := if r.active t k then r.scale t * r.multiplicity k else 0
    price := r.price t
    input := r.stockAt t t
    output := r.stockAt t (t+1) }

private theorem one_eval (i : Fin d) (p : Fin d → ℝ) :
    evaluate ((Frame.full (Fin d)).gen i) p = p i := by
  simp [Frame.full,evaluate,Pi.single_apply,ite_mul,eq_comm]

private theorem mask_apply (v : Fin d → ℤ) (i : Fin d) :
    applyInt r.maskedCopy v i = if i ∈ r.sites then v i else 0 := by
  by_cases hi : i ∈ r.sites <;> simp [applyInt, maskedCopy, hi, Frame.full, dot, Pi.single_apply, ite_mul, eq_comm]

variable {r} [Fintype K]

private theorem stockAt_nonneg (h : r.Prepared A) (t u : ℕ) (hu : u ≤ n) :
    0 ≤ r.stockAt t u := by
  intro i
  by_cases hi : i ∈ r.sites
  · simpa [stockAt, hi] using mul_nonneg (h.scales t) (h.stocks u hu i hi)
  · simp [stockAt, hi]

theorem valid (h : r.Prepared A) {t : ℕ} (ht : t < n) : (r.track t).Valid A (1/2) := by
  have hd : Fintype.card (Fin d) ≤ A.width := by simpa using h.width.le
  refine ⟨hd, hd, ?_, stockAt_nonneg h t t ht.le, stockAt_nonneg h t (t+1) (by omega), ?_,
    fun _ => Frame.full_valid h.full, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : r.active t k
    · simpa [track, hk] using mul_nonneg (h.scales t) (h.weights k)
    · simp [track, hk]
  · intro k
    by_cases hk : r.active t k
    · intro i
      by_cases hi : i ∈ r.sites
      · simpa [track, hk, maskedCopy, hi] using (Frame.full_valid le_rfl).generators i
      · simp [track, hk, maskedCopy, hi]
    · simp [track, hk, Fits]
  · intro k i
    by_cases hk : r.active t k
    · simp only [track, hk, if_true, pricedTerm, one_eval]
      have hm : applyInt r.maskedCopy ((Frame.full (Fin d)).gen i) =
          if i ∈ r.sites then (Frame.full (Fin d)).gen i else 0 := by
        ext j
        rw [mask_apply]
        by_cases hi : i ∈ r.sites <;> by_cases hij : j = i <;> simp [hij, hi, Frame.full]
      rw [hm]
      by_cases hi : i ∈ r.sites
      · simp [hi, one_eval]
      · simp [hi, evaluate, h.outside t i hi]
    · simp [track, hk, evaluate, applyInt, dot]
  · intro k
    by_cases hk : r.active t k
    · have hp : 0 < r.scale (r.time k) := by simpa only [hk.1] using hk.2
      have hm := h.tests k hp
      simpa [track, hk, hk.1] using hm
    · simp only [track, hk, if_false]
      refine ⟨h.ready k, h.limited k, ?_⟩
      intro m _ _ w _
      simp [reserve, value, zero_dotProduct]
  · intro k
    by_cases hk : r.active t k <;> simpa [track, hk, pricedTerm] using h.guards k
  · intro k
    by_cases hk : r.active t k <;> simpa [track, hk, pricedTerm] using h.small k

theorem flow_eq (h : r.Prepared A) (t : ℕ) (i : Fin d) : (r.track t).change i =
    if i ∈ r.sites then r.scale t*r.movement t i else 0 := by
  rw [Moment.change, flow]
  by_cases hi : i ∈ r.sites
  · rw [if_pos hi, movement, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : (r.time k : ℕ) = t
    · by_cases hs : 0 < r.scale t
      · simp [track, active, hk, hs, maskedCopy, hi, one_eval, changeOf, pricedTerm, mul_assoc]
      · have hzero := le_antisymm (le_of_not_gt hs) (h.scales t)
        simp [track, active, hzero]
    · simp [track, active, hk]
  · rw [if_neg hi]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : r.active t k <;> simp [track, hk, maskedCopy, hi, evaluate]

theorem fault_eq (h : r.Prepared A) {t : ℕ} (ht : t < n) (i : Fin d) :
    (r.track t).fault i = 0 := by
  rw [Moment.fault, flow_eq h]
  by_cases hi : i ∈ r.sites
  · simp [track, stockAt, hi, ← mul_sub, h.balanced t ht i hi]
  · simp [track, stockAt, hi]

theorem load (h : r.Prepared A) {t : ℕ} (ht : t < n) (E : ℕ) :
    (r.track t).load E = r.scale t*r.lengthAt t/E := by
  rw [Moment.load, sum_eq_zero (fun i _ => fault_eq h ht i), zero_add, Moment.wear,
    lengthAt, mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : (r.time k : ℕ) = t
  · by_cases hs : 0 < r.scale t
    · simp [track, active, hk, hs, wear, Frame.full_error, pricedTerm, div_eq_mul_inv, mul_assoc]
    · have hzero := le_antisymm (le_of_not_gt hs) (h.scales t)
      simp [track, active, hzero]
  · simp [track, active, hk]

theorem cost (h : r.Prepared A) (t : ℕ) : (r.track t).cost = r.scale t*r.costAt t := by
  rw [Moment.cost, costAt, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : (r.time k : ℕ) = t
  · by_cases hs : 0 < r.scale t
    · simp [track, active, hk, hs, Shorten.costs, Term.gain, value, pricedTerm, mul_assoc]
    · have hzero := le_antisymm (le_of_not_gt hs) (h.scales t)
      simp [track, active, hzero]
  · simp [track, active, hk]

end VASS.Ordinary.Raw.Terminal.Redemption.FL.PriceRecords
