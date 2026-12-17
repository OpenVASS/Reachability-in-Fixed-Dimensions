import Proofs.Upper.FLDual.Original
import Proofs.Upper.FLDual.Stock

/-! Read the finite certificate on physical stock coordinates. The
positions of all words stay at their original comparison cuts. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix Travel VASS.Linear.Ordered VASS.Linear VASS.Linear.Ledger VASS.Linear.Timeline Retain

variable {d n P : ℕ} {T : Finset (Fin d)} {i : Fin d} {S : Positions d n P}
    {x : Stock d} {z : T → ℝ} {m : Fin (n+1) → T → ℝ}

def physicalPrice (T : Finset (Fin d)) (z : T → ℝ) (m : Fin (n+1) → T → ℝ)
    (t : ℕ) (i : Fin d) : ℝ :=
  if hi : i ∈ T then stockPrice z m t ⟨i,hi⟩ else 0

noncomputable def physicalStock (S : Positions d n P) (x : Stock d) (t : ℕ) : Stock d :=
  x+((List.ofFn S.old).take t).sum

noncomputable def physicalPairing (S : Positions d n P) (T : Finset (Fin d)) (p : ℕ → Stock d)
    (a : Fee d P → ℝ) (t : Fin n) (w : List (Arc d)) : ℝ :=
  (∑ i ∈ T, p t i * (liftRow (effect w)) i) + a ⬝ᵥ spent S.letter [liftRow (effect w)]

theorem physicalStock_nonneg (hp : VASS.Linear.Ledger.Paid T x (List.ofFn S.old))
    (t : ℕ) (hi : i ∈ T) : 0 ≤ physicalStock S x t i :=
  hp _ (List.take_prefix t _) i hi

theorem physicalPrice_mono (hm : 0 ≤ m) : Monotone (physicalPrice T z m) := by
  intro s t h i
  by_cases hi : i ∈ T
  · simpa [physicalPrice,hi] using stockPrice_mono z hm h (⟨i,hi⟩ : T)
  simp [physicalPrice,hi]

theorem physicalPrice_step (hi : i ∈ T) {t : ℕ} (ht : t+1 ≤ n) :
    physicalPrice T z m (t+1) i - physicalPrice T z m t i =
      m ⟨t+1,Nat.lt_succ_of_le ht⟩ ⟨i,hi⟩ := by
  let k : Fin n := ⟨t,by omega⟩
  simpa [physicalPrice,hi,k] using stockPrice_step z m k (⟨i,hi⟩ : T)

theorem physicalPrice_interval (hi : i ∈ T) {u v : ℕ} (hu : u ≤ v) :
    physicalPrice T z m v i - physicalPrice T z m u i =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (n+1) => u < t.val ∧ t.val ≤ v), m t ⟨i,hi⟩ := by
  simpa [physicalPrice,hi] using stockPrice_interval z m (⟨i,hi⟩ : T) hu

theorem physicalPrice_rises (hm : 0 ≤ m) (hi : i ∈ T) {u v : ℕ} (hu : u ≤ v)
    {J : Finset (Fin (n+1))} (hJ : ∀ t ∈ J, u < t.val ∧ t.val ≤ v)
    (hr : 4 ≤ ∑ t ∈ J, m t ⟨i,hi⟩) : 4 ≤ physicalPrice T z m v i - physicalPrice T z m u i := by
  rw [physicalPrice_interval hi hu]
  exact hr.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun t h => by simpa using hJ t h)
    (fun t _ _ => hm t ⟨i,hi⟩))

theorem physicalPairing_eq (a : Fee d P → ℝ) (t : Fin n) (w : List (Arc d)) :
    physicalPairing S T (physicalPrice T z m) a t w = pairing z m a (S.step T t w) := by
  unfold physicalPairing pairing
  congr 1
  change (∑ i ∈ T, physicalPrice T z m t i * (liftRow (effect w)) i) =
    ∑ i : T, stockPrice z m t i * (liftRow (effect w)) i
  rw [← Finset.sum_finset_coe]
  exact Finset.sum_congr rfl fun i _ => by simp [physicalPrice]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
