import Proofs.Upper.WeightedAccount.Seams

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping Travel.Pricing

variable {d n P D L H E : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s M F : ℝ} {i : Fin d}
    {K : Type} [Fintype K] {f : Fin n → Stock d} {ρ : ℕ → Stock d}
    {a : ℕ → ℝ} {power : ℕ → ℕ} {W : Schedule S D L O T x s power K}

theorem weighted_account : WeightedAccount := by
  intro d n T U x f ρ a z M F δ s p B hu hp hr hd hs ha hz
  have hn : p.length = n := List.length_ofFn
  have ht (t : ℕ) (h : t < n) : t < p.length := hn.symm ▸ h
  have left (t : ℕ) (h : t < n) :=
    scaled_bounds hu hp t (ha.weights _ (ht t h)).1 ha.cap (ha.inputs _ (ht t h))
  have right (t : ℕ) (h : t < n) :=
    scaled_bounds hu hp (t+1) (ha.weights _ (ht t h)).1 ha.cap (ha.outputs _ (ht t h))
  refine ⟨⟨fun t h => (left t h).1, fun t h => (right t h).1, ?_⟩,
    fun t h => ⟨(left t h).2,(right t h).2⟩, ?_, ?_, ?_⟩
  · intro t _ i
    by_cases h : i ∈ U
    · simpa [B,book,h] using hr.1 (Nat.le_succ t) i
    · simp [B,book,h]
  · intro t h he
    funext i
    by_cases hi : i ∈ U
    · simp [B,book,hi]
    · simpa [B,book,hi] using (hz t h he i hi).symm
  · intro i hi t
    simp [B,book,hi]
  · intro i hi
    calc
      _ ≤ ∑ t ∈ Finset.range (n-1),
          (|a t - a (t+1)| * levelAt U x p (t+1) + 2*δ) := by
            apply Finset.sum_le_sum
            intro t ht'
            have := Finset.mem_range.mp ht'
            exact seam_bound hu hp hr hd ha z hi (by omega)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        apply add_le_add _ _
        · refine le_trans ?_ ha.seams
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_mono (by change n - 1 ≤ p.length; omega)
          · exact fun t _ _ => mul_nonneg (abs_nonneg _) (level_nn hu hp _)
        · have hc : ((n-1:ℕ):ℝ) ≤ n+1 := by exact_mod_cast Nat.sub_le .. |>.trans (Nat.le_succ n)
          linarith only [hs, mul_le_mul_of_nonneg_right hc hd.le]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
