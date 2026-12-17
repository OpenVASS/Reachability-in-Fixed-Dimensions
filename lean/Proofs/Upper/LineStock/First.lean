import Proofs.Upper.LineStock.Balance

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

namespace Matching

variable {i j : Fin n} {z u v : ℝ × (Fin n → ℝ)} {S T : Finset (Fin n)}

theorem step (f : Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) (i : Fin n) :
    amount f z (i.val+1) = amount f z i.val + z.2 i * f i := by
  have he : amount f z (i.val+1) = amount f z i.val +
      ∑ j, if j = i then z.2 j * f j else 0 := by
    rw [amount,amount,add_assoc,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j.val i.val with h|h|h
    · simp [h,Nat.lt_succ_of_lt h,show j ≠ i from fun he => h.ne (congrArg Fin.val he)]
    · rw [Fin.ext h];simp
    · simp [not_lt_of_ge (Nat.succ_le_of_lt h),not_lt_of_ge h.le,
        show j ≠ i from fun he => h.ne' (congrArg Fin.val he)]
  simpa using he

theorem Solvent.high (hz : Solvent f z) (h : ∀ j : Fin n, j.val < k → 0 ≤ z.2 j * f j)
    (hi : i.val < k) : z.2 i * f i ≤ amount f z k := by
  have he : (if i.val < k then z.2 i * f i else 0) ≤
      ∑ j, if j.val < k then z.2 j * f j else 0 := by
    apply single_le_sum (fun j _ => ?_) (mem_univ i)
    split
    · exact h j ‹_›
    exact le_rfl
  rw [if_pos hi] at he
  exact he.trans (le_add_of_nonneg_left hz.cash)

theorem spot_mono (h : ∀ j, 0 ≤ z.2 j) (i : Fin n) : ∀ j, spot i (z.2 i) j ≤ z.2 j := by
  intro j
  by_cases e : j = i
  · simp [spot,e]
  simpa [spot,e] using h j

theorem savings (hz : Solvent f z) (h : ∀ j, 0 ≤ z.2 j * f j) (i : Fin n) :
    ∃ u, Pair f u ∧ Solvent f (z-u) ∧ u.2 i = z.2 i := by
  refine ⟨(0,spot i (z.2 i)),⟨⟨le_rfl,?_,?_⟩,one_time _ _⟩,
    subtract hz.cash (spot_mono hz.weights i) ?_,by simp [spot]⟩
  · intro j
    exact ite_nonneg (hz.weights i) le_rfl
  · intro k
    rw [single,zero_add]
    exact ite_nonneg (h i) le_rfl
  · intro k
    rw [single,zero_add]
    split
    · exact hz.high (fun j _ => h j) ‹_›
    exact hz.floor k

theorem initial (hz : Solvent f z) (hj : z.2 j * f j < 0)
    (h : ∀ i < j, z.2 i * f i = 0) :
    ∃ u, Pair f u ∧ Solvent f (z-u) ∧ u.2 j = z.2 j := by
  have hpre (k : ℕ) (hk : k ≤ j.val) : amount f z k = z.1 := by
    rw [amount,sum_eq_zero,add_zero]
    intro i _
    split
    · exact h i (Fin.lt_def.mpr (lt_of_lt_of_le ‹_› hk))
    · rfl
  have hcash : -(z.2 j * f j) ≤ z.1 := by
    have h₀ := hz.floor (j.val+1)
    rw [step,hpre _ le_rfl] at h₀
    linarith
  refine ⟨(-(z.2 j * f j),spot j (z.2 j)),⟨⟨neg_nonneg.mpr hj.le,?_,?_⟩,one_time _ _⟩,
    subtract hcash (spot_mono hz.weights j) ?_,by simp [spot]⟩
  · intro i
    exact ite_nonneg (hz.weights j) le_rfl
  · intro k
    rw [single]
    split <;> linarith
  · intro k
    rw [single]
    split
    · rw [neg_add_cancel];exact hz.floor _
    · rw [add_zero,hpre k (le_of_not_gt ‹_›)]
      exact hcash

end Matching
end VASS.Ordinary.Raw.Terminal
