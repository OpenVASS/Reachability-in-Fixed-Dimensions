import Proofs.Upper.Minors.Row

/-! The enlarged determinant bound is the old bound times one
factor mM per added row or column. The entry bound is local to
the enlargement and need not be asserted on the old block. -/

namespace VASS.Linear

variable {I J : Type} {A : J → I → ℤ} {R : Finset J} {C : Finset I}
    {δ m M : ℕ}

theorem BlockBound.rows [Fintype J] (h : BlockBound A R C δ)
    (hm : 1 ≤ m) (hj : Fintype.card J ≤ m) (hp : 1 ≤ M)
    (he : ∀ j ∈ R, ∀ i, (A j i).natAbs ≤ M) : BlockBound A ∅ C ((m*M)^R.card*δ) := by
  classical
  induction R using Finset.induction_on generalizing δ with
  | empty => simpa using h
  | @insert j R hne ih =>
    have h₀ := h.row hm hj hp (he j (Finset.mem_insert_self ..))
    have h₁ := ih h₀ (fun k hk => he k (Finset.mem_insert_of_mem hk))
    rw [Finset.card_insert_of_notMem hne,pow_succ,Nat.mul_assoc]
    exact h₁

theorem BlockBound.flip (h : BlockBound A R C δ) :
    BlockBound (fun i j => A j i) C R δ := by
  intro n r c hr hc
  change (square A c r).transpose.det.natAbs ≤ δ
  rw [Matrix.det_transpose]
  exact h _ _ _ hc hr

theorem expansion : Expansion := by
  intro I J _ _ A R C m M δ hm hj hi hp h he n r c
  have h₀ := h.rows hm hj hp (fun j hj i => he j i (Or.inl hj))
  have h₁ := h₀.flip.rows hm hi hp (fun i hx j => he j i (Or.inr hx))
  rw [Nat.add_comm R.card,pow_add,Nat.mul_assoc]
  exact h₁.flip n r c (by simp) (by simp)

theorem bit_expansion : BitExpansion := by
  intro I J _ _ A R C B k hj hi hk h he n r c
  have hp : 1 ≤ 2^B := Nat.pow_pos (by decide)
  apply le_trans (expansion A R C _ _ _ hp hj hi hp h he n r c)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.mul_pos hp hp) hk))
  rw [← pow_add,← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun x => (2 : ℕ)^x) (by ring))

end VASS.Linear
