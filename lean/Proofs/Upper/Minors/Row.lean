import Statements.Expansion
import Proofs.Upper.Minors.Maximum
import Proofs.Upper.Linear.Read

/-! Expand a minor on one of the new rows. If the determinant
is nonzero, the selected row occurs only once. -/

namespace VASS.Linear

variable {I J : Type} {A : J → I → ℤ} {R : Finset J} {C : Finset I}
    {δ m M n : ℕ}

theorem det_row_bound {T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}
    (k : Fin (n+1)) (hm : n+1 ≤ m) (hs : ∀ j, (T k j).natAbs ≤ M)
    (hb : ∀ j : Fin (n+1), (T.submatrix k.succAbove j.succAbove).det.natAbs ≤ δ) :
    T.det.natAbs ≤ m*M*δ := by
  rw [Matrix.det_succ_row T k,Nat.mul_assoc]
  have he : (Finset.univ : Finset (Fin (n+1))).card ≤ m := by simpa using hm
  apply le_trans _ (Nat.mul_le_mul_right (M*δ) he)
  apply sum_abs_le
  intro j
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
  exact Nat.mul_le_mul (hs j) (hb j)

theorem BlockBound.one_le (h : BlockBound A R C δ) : 1 ≤ δ := by
  have he := h 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rwa [Matrix.det_isEmpty,Int.natAbs_one] at he

theorem BlockBound.row [Fintype J] [DecidableEq J] {a : J}
    (h : BlockBound A (insert a R) C δ) (hm : 1 ≤ m) (hj : Fintype.card J ≤ m)
    (hp : 1 ≤ M) (he : ∀ i, (A a i).natAbs ≤ M) : BlockBound A R C (m*M*δ) := by
  intro n r c hr hc
  have hd := Nat.le_mul_of_pos_left δ (Nat.mul_pos hm hp)
  by_cases hx : ∃ k, r k = a
  · obtain ⟨k,e⟩ := hx
    cases n with
    | zero => exact Fin.elim0 k
    | succ n =>
      by_cases hz : (square A r c).det = 0
      · simp [hz]
      have hi := square_rows hz
      have hl : n+1 ≤ m := by
        simpa using (Fintype.card_le_of_injective r hi).trans hj
      apply det_row_bound k hl (fun j => by rw [square_apply,e];exact he _)
      intro j
      apply h n (r ∘ k.succAbove) (c ∘ j.succAbove) _ (fun i => hc _)
      intro i hg
      rcases Finset.mem_insert.mp hg with ha|ha
      · exact Fin.succAbove_ne k i (hi (ha.trans e.symm))
      exact hr _ ha
  · push Not at hx
    exact (h n r c (fun i => by simp [hx i,hr i]) hc).trans hd

end VASS.Linear
