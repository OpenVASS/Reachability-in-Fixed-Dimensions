import Statements.Minors

/-! A cofactor vector on n+1 columns. Appending a test row to an
n-row array expresses its reading on the vector as a determinant. -/

namespace VASS.Linear.Minor

variable {I J : Type} {A : J → I → ℤ} {n : ℕ}

def front {X : Type} (x : X) (v : Fin n → X) : Fin (n+1) → X :=
  Fin.cons (α := fun _ => X) x v

@[simp] theorem front_zero {X : Type} (x : X) (v : Fin n → X) : front x v 0 = x :=
  Fin.cons_zero ..

@[simp] theorem front_succ {X : Type} (x : X) (v : Fin n → X) (k : Fin n) :
    front x v k.succ = v k := Fin.cons_succ ..

theorem front_inj {X : Type} {x : X} {v : Fin n → X}
    (hi : Function.Injective v) (he : ∀ k, v k ≠ x) : Function.Injective (front x v) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ => rfl
  · intro h
    exact (he _ h.symm).elim
  · intro h
    exact (he _ h).elim
  · intro h
    exact congrArg Fin.succ (hi h)

def cof (A : J → I → ℤ) (r : Fin n → J) (c : Fin (n+1) → I) (k : Fin (n+1)) :=
  (-1 : ℤ)^k.val * (square A r (c ∘ k.succAbove)).det

theorem cof_zero (r : Fin n → J) (c : Fin n → I) (i : I) :
    cof A r (front i c) 0 = (square A r c).det := by
  simp [cof,Fin.succAbove_zero,Function.comp_def]

theorem cof_le {δ : ℕ} (h : MinorBound A δ) (r : Fin n → J)
    (c : Fin (n+1) → I) (k : Fin (n+1)) : (cof A r c k).natAbs ≤ δ := by
  rw [cof,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
  exact h _ _ _

theorem expand (j : J) (r : Fin n → J) (c : Fin (n+1) → I) :
    ∑ k, A j (c k) * cof A r c k = (square A (front j r) c).det := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro k _
  have he : (square A (front j r) c).submatrix Fin.succ k.succAbove =
      square A r (c ∘ k.succAbove) := rfl
  rw [he,cof,mul_comm ((-1 : ℤ)^k.val) ((square A (front j r) c) 0 k),mul_assoc]
  rfl

end VASS.Linear.Minor
