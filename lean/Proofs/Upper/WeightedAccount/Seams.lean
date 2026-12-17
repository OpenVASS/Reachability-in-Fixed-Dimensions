import Statements.WeightedAccount
import Proofs.Upper.PriceSchedules.Theorem
import Proofs.Upper.OmitTests.Mass

/-! A change of the sampled fraction costs at most that difference
times the total stock. A change of the rate costs at most two
copies of the tolerance on the coordinate that changed. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping Travel.Pricing

variable {d n P D L H E : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s M F : ℝ} {i : Fin d}
    {K : Type} [Fintype K] {f : Fin n → Stock d} {ρ : ℕ → Stock d}
    {a : ℕ → ℝ} {power : ℕ → ℕ} {W : Schedule S D L O T x s power K}

theorem stock_at (hu : U ⊆ T) (hp : Ledger.Paid T x p) (t : ℕ) :
    ∀ i ∈ U, 0 ≤ (x+(p.take t).sum) i :=
  fun i hi => hp _ (List.take_prefix ..) i (hu hi)

theorem level_nn (hu : U ⊆ T) (hp : Ledger.Paid T x p) (t : ℕ) :
    0 ≤ levelAt U x p t := mass_nonneg (stock_at hu hp t)

theorem scaled_bounds (hu : U ⊆ T) (hp : Ledger.Paid T x p) (t : ℕ)
    (ha : 0 ≤ α) (hm : 0 ≤ M) (hc : α * levelAt U x p t ≤ M) :
    0 ≤ α • mask U (x+(p.take t).sum) ∧
    α • mask U (x+(p.take t).sum) ≤ (fun _ => M) := by
  constructor <;> intro i <;> simp only [Pi.smul_apply, smul_eq_mul, mask_at, Pi.zero_apply]
  · split
    · exact mul_nonneg ha (stock_at hu hp t i ‹_›)
    · simp
  · split
    · exact (mul_le_mul_of_nonneg_left (le_mass ‹_› (stock_at hu hp t)) ha).trans hc
    · simpa using hm

theorem seam_bound (hu : U ⊆ T) (hp : Ledger.Paid T x (List.ofFn f))
    (hr : PricesAt T x f ρ δ) (hd : 0 < δ)
    (ha : Sample U x (List.ofFn f) a M F) (z : Stock d) (hi : i ∈ U)
    {t : ℕ} (ht : t+1 < n) :
    (book U x (List.ofFn f) ρ a z).seam t i ≤
      |a t - a (t+1)| * levelAt U x (List.ofFn f) (t+1) + 2*δ := by
  let p := List.ofFn f
  let y := x + (p.take (t+1)).sum
  have hy : 0 ≤ y i := stock_at hu hp _ i hi
  simp only [Timeline.Account.seam, book, Pi.smul_apply, smul_eq_mul, mask_at, if_pos hi]
  split
  · rw [← sub_mul, abs_mul, abs_of_nonneg hy]
    exact (mul_le_mul_of_nonneg_left (le_mass hi (stock_at hu hp _)) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · rename_i hj
    have hj' : y i ≤ δ := hr.2.2 t ht i (hu hi) hj
    have l : a t * y i ≤ δ := (mul_le_of_le_one_left hy
      (ha.weights t (by simp only [List.length_ofFn]; omega)).2).trans hj'
    have r : a (t+1) * y i ≤ δ := (mul_le_of_le_one_left hy
      (ha.weights (t+1) (by simpa using ht)).2).trans hj'
    exact (add_le_add l r).trans (by
      rw [two_mul]
      exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (level_nn hu hp _)))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
