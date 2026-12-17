import Proofs.Upper.PlanarStock.Position

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

structure Change (m : Fin n → Stock d) (a : Fin n → ℝ) (l r : ℕ)
    (f : Fin n → ℝ) : Prop where
  support : ∀ k, k ∉ active a l r → f k = 0
  nonzero : ∃ k, 0 < f k
  endpt : ∑ k, rescale m f k = 0
  cost : ∑ k, rescale (variation ∘ m) f k = 0

theorem dependence (m : Fin n → Stock d) (h : 2*d < (active a l r).card) :
    ∃ f, Change m a l r f := by
  classical
  let s := active a l r
  let v (k : Fin n) : Stock d × Stock d := (m k,variation (m k))
  obtain ⟨b,hb,k,hk,hk'⟩ := Conic.relation (s := s) v
    (by simpa [Stock,two_mul,s] using h)
  let f (k : Fin n) := if k ∈ s then b k else 0
  have he : ∑ k, f k • v k = 0 := by
    rw [← hb,← sum_subset (subset_univ s) (f := fun k => f k • v k)
      (fun _ _ hn => by simp [f,hn])]
    exact sum_congr rfl fun k hk => by simp [f,hk]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  rw [Prod.fst_sum] at h₁
  rw [Prod.snd_sum] at h₂
  exact ⟨f,fun k hn => if_neg hn,⟨k,by simp [f,hk,hk']⟩,h₁,h₂⟩

namespace Change

variable (hc : Change m a l r f)
include hc

theorem left (hs : s ≤ l) : pos m f s = 0 := by
  unfold pos beforeSum
  apply sum_eq_zero
  intro k _
  by_cases hk : k.val < s
  · rw [if_pos hk,rescale,hc.support _ (fun he => (hk.trans_le hs).not_ge
      (active_iff.mp he).1),zero_smul]
  exact if_neg hk

theorem right (hs : r ≤ s) : pos m f s = 0 := by
  rw [← hc.endpt,pos,beforeSum]
  apply sum_congr rfl
  intro k _
  rcases lt_or_ge k.val s with he|he
  · exact if_pos he
  rw [if_neg he.not_gt,rescale,hc.support _ (fun hk =>
    (hs.trans he).not_gt (active_iff.mp hk).2.1),zero_smul]

theorem inactive (ha : a k = 0) : f k = 0 :=
  hc.support _ fun hk => (active_iff.mp hk).2.2.ne' ha

theorem tight (ha : ∀ k, 0 ≤ a k) (hu : Unbroken J α m a l r) (hi : i ∈ J)
    (hz : α i + pos m a s i = 0) : pos m f s i = 0 := by
  by_cases hm : ∃ k, m k i ≠ 0
  · induction s with
    | zero => rw [hc.left (Nat.zero_le _)];rfl
    | succ s ih =>
      by_cases hn : n ≤ s
      · rw [pos_full _ _ (Nat.le_succ_of_le hn),hc.endpt];rfl
      by_cases hr : r ≤ s+1
      · rw [hc.right hr];rfl
      by_cases hl : s+1 ≤ l
      · rw [hc.left hl];rfl
      let k : Fin n := ⟨s,by omega⟩
      have h₀ : a k = 0 := le_antisymm (not_lt.mp (fun h =>
        hu i k ⟨hi,hm,h,hz⟩ (by unfold k;simp;omega) (by exact Nat.lt_of_not_le hr))) (ha k)
      change α i + pos m a (k.val+1) i = 0 at hz
      rw [pos_step,h₀,zero_smul,add_zero] at hz
      change pos m f (k.val+1) i = _
      rw [pos_step,hc.inactive h₀,zero_smul,add_zero]
      exact ih hz
  push Not at hm
  rw [pos,beforeSum,sum_apply]
  apply sum_eq_zero
  intro k _
  split <;> simp [rescale,hm]

end Change

end StockPath
end VASS.Ordinary.Raw.Terminal
