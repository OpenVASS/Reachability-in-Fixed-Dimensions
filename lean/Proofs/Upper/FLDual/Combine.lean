import Statements.FLDual
import Proofs.Upper.TimedPrices.Bounds

/-! Price controls and their charges are linear in the quoted rows. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix VASS.Linear.Timeline

variable {n : ℕ} {I J K Q : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype Q]
    {P : Job n I J} {v : K → VASS.Linear.Timeline.Step n I J} {x : K → ℝ}
    {z : I → ℝ} {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {b c : ℝ}

omit [Fintype I] [Fintype J] [Fintype K] [Fintype Q] in
theorem price_scale (c : ℝ) (m : Fin (n+1) → I → ℝ) (t : ℕ) :
    price (c • m) t = c • price m t := by
  funext i
  simp only [price,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by split <;> simp

omit [Fintype K] [Fintype Q] in
theorem pairing_scale (c : ℝ) (z : I → ℝ) (m : Fin (n+1) → I → ℝ) (a : J → ℝ)
    (w : VASS.Linear.Timeline.Step n I J) : pairing (c • z) (c • m) (c • a) w = c * pairing z m a w := by
  rw [pairing,stockPrice,price_scale,← smul_sub,smul_dotProduct,smul_dotProduct,pairing,stockPrice]
  simp [mul_add]

omit [Fintype J] [Fintype Q] in
theorem stockGap_scale (c : ℝ) (m : Fin (n+1) → I → ℝ) :
    stockGap P v x (c • m) = c * stockGap P v x m := by
  simp only [stockGap,Pi.smul_apply,smul_dotProduct,smul_eq_mul,Finset.mul_sum]

omit [Fintype Q] in
theorem Prices.scale (h : Prices P v x z m a b) (hc : 0 ≤ c) :
    Prices P v x (c • z) (c • m) (c • a) (c*b) := by
  refine ⟨fun t i => mul_nonneg hc (h.cuts t i),fun j => mul_nonneg hc (h.fees j),fun k => ?_,?_⟩
  · rw [pairing_scale]
    exact mul_nonneg hc (h.options k)
  simp only [pairing_scale,stockGap_scale]
  have he : (∑ k, x k * (c * pairing z m a (v k))) = c * ∑ k, x k * pairing z m a (v k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm ..
  rw [he,← mul_add]
  exact mul_le_mul_of_nonneg_left h.charge hc

omit [Fintype I] [Fintype J] [Fintype K] in
theorem price_add_family (m : Q → Fin (n+1) → I → ℝ) (t : ℕ) :
    price (∑ q, m q) t = ∑ q, price (m q) t := by
  funext i
  simp only [price,Finset.sum_apply]
  trans ∑ (h : Fin (n+1)), ∑ q, if t < h.val then m q h i else 0
  · exact Finset.sum_congr rfl fun h _ => by split <;> simp
  exact Finset.sum_comm

omit [Fintype K] in
theorem pairing_add_family (z : Q → I → ℝ) (m : Q → Fin (n+1) → I → ℝ) (a : Q → J → ℝ)
    (w : VASS.Linear.Timeline.Step n I J) : pairing (∑ q, z q) (∑ q, m q) (∑ q, a q) w =
      ∑ q, pairing (z q) (m q) (a q) w := by
  simp only [pairing,stockPrice,price_add_family,← Finset.sum_sub_distrib,sum_dotProduct,
    Finset.sum_add_distrib]

omit [Fintype J] in
theorem stockGap_add_family (m : Q → Fin (n+1) → I → ℝ) :
    stockGap P v x (∑ q, m q) = ∑ q, stockGap P v x (m q) := by
  simp only [stockGap,Finset.sum_apply,sum_dotProduct]
  exact Finset.sum_comm

theorem Prices.add_family {z : Q → I → ℝ} {m : Q → Fin (n+1) → I → ℝ} {a : Q → J → ℝ}
    {b : Q → ℝ} (h : ∀ q, Prices P v x (z q) (m q) (a q) (b q)) :
    Prices P v x (∑ q, z q) (∑ q, m q) (∑ q, a q) (∑ q, b q) := by
  constructor
  · intro t i
    simp only [Finset.sum_apply]
    exact Finset.sum_nonneg fun q _ => (h q).cuts t i
  · intro j
    simp only [Finset.sum_apply]
    exact Finset.sum_nonneg fun q _ => (h q).fees j
  · intro k
    rw [pairing_add_family]
    exact Finset.sum_nonneg fun q _ => (h q).options k
  simp only [pairing_add_family,stockGap_add_family,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := K)),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => (h q).charge

omit [Fintype I] [Fintype J] [Fintype K] [Fintype Q] in
theorem stockPrice_step (z : I → ℝ) (m : Fin (n+1) → I → ℝ) (k : Fin n) (i : I) :
    stockPrice z m (k.val+1) i - stockPrice z m k i = m k.succ i := by
  simp only [stockPrice,Pi.sub_apply]
  rw [price_step]
  ring

omit [Fintype I] [Fintype J] [Fintype K] [Fintype Q] in
theorem stockPrice_mono (z : I → ℝ) (hm : 0 ≤ m) : Monotone (stockPrice z m) :=
  fun _ _ h i => sub_le_sub_left (price_antitone hm h i) _

end VASS.Ordinary.Raw.Terminal.Redemption.FL
