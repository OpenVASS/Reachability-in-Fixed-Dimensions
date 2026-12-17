import Proofs.Upper.Minors.Maximum
import Proofs.Upper.Linear.Read

/-! Expansion on a signed unit column loses no factor. Every
nonzero determinant sees distinct original row indices, so the
expansion has at most one nonzero term. -/

namespace VASS.Linear

variable {I J : Type} {A : J → I → ℤ} {δ n : ℕ}

theorem det_unit {M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (k : Fin (n+1))
    (hs : ∀ i, (M i k).natAbs ≤ 1)
    (hu : ∀ i j, M i k ≠ 0 → M j k ≠ 0 → i = j)
    (hb : ∀ i : Fin (n+1), (M.submatrix i.succAbove k.succAbove).det.natAbs ≤ δ) :
    M.det.natAbs ≤ δ := by
  rw [Matrix.det_succ_column M k]
  by_cases h : ∃ i, M i k ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,
        Int.natAbs_one,one_pow,one_mul]
      exact (Nat.mul_le_mul (hs i) (hb i)).trans (one_mul _).le
    · intro j _ hj
      have he : M j k = 0 := Classical.byContradiction fun hn => hj (hu j i hn hi)
      simp [he]
    · simp
  push Not at h
  simp [h]

theorem MinorBound.one_le (h : MinorBound A δ) : 1 ≤ δ := by
  have he := h 0 Fin.elim0 Fin.elim0
  rwa [Matrix.det_isEmpty,Int.natAbs_one] at he

theorem units_at [DecidableEq J] (r : Fin n → J) (c : Fin n → I ⊕ J ⊕ J)
    (k : Fin n) (j : J ⊕ J) (he : c k = .inr j) (i : Fin n) :
    ((square (withUnits A) r c i k).natAbs ≤ 1) ∧
    (square (withUnits A) r c i k ≠ 0 → r i = Sum.elim id id j) := by
  cases j <;> simp only [square_apply,he,withUnits,Sum.elim_inr,Sum.elim_inl,id_eq] <;>
    split <;> simp_all

theorem unit_minors : UnitMinors := by
  intro I J _ A δ h n r c
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty,Int.natAbs_one]
    exact h.one_le
  | succ n ih =>
    by_cases hz : (square (withUnits A) r c).det = 0
    · simp [hz]
    by_cases he : ∃ k j, c k = .inr j
    · obtain ⟨k,j,he⟩ := he
      have hf := units_at (A := A) r c k j he
      refine det_unit k (fun i => (hf i).1) ?_ (fun i => ih (r ∘ i.succAbove)
        (c ∘ k.succAbove))
      exact fun a b ha hb => square_rows hz (((hf a).2 ha).trans ((hf b).2 hb).symm)
    have hc (k) : ∃ i, c k = .inl i := by
      cases hg : c k with
      | inl i => exact ⟨_,rfl⟩
      | inr j => exact (he ⟨k,j,hg⟩).elim
    choose v hv using hc
    have hg : square (withUnits A) r c = square A r v := by
      apply Matrix.ext
      intro i k
      rw [square_apply,hv]
      rfl
    rw [hg]
    exact h _ _ _

end VASS.Linear
