import Statements.StrictSystem
import Proofs.Upper.Farkas.Dual

/-! Represent the prescribed vector (0,1) up to a positive factor with
one surplus variable per strict output. -/

namespace VASS.Linear.Dual

variable {I J T : Type} [DecidableEq T]
    (L : J → I → ℤ) (O : T → I → ℤ)

def column : I ⊕ T → J ⊕ T → ℤ
  | .inl i => Sum.elim (fun j => L j i) (fun t => O t i)
  | .inr t => Sum.elim (fun _ => 0) (fun s => if s = t then -1 else 0)

def target : J ⊕ T → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem column_fits {M : ℕ} (hm : 1 ≤ M) (hl : Fits M L) (ho : Fits M O) :
    Fits M (column L O) := by
  rintro (i|t) (j|s)
  · exact hl j i
  · exact ho s i
  · exact Nat.zero_le _
  · simp only [column,Sum.elim_inr]
    split <;> simp [hm]

omit [DecidableEq T] in
theorem target_fits {M : ℕ} (hm : 1 ≤ M) (a : J ⊕ T) :
    (target a).natAbs ≤ M := by
  cases a
  · exact Nat.zero_le _
  · exact hm

variable [Fintype T] [Fintype J] [Fintype I]

omit [Fintype J] in
theorem equation (j : J) (x : I ⊕ T → ℕ) :
    read (fun i => column L O i (.inl j)) x = read (L j) (fun i => x (.inl i)) := by
  simp [read,Fintype.sum_sum_type,column]

omit [Fintype J] in
theorem output (t : T) (x : I ⊕ T → ℕ) :
    read (fun i => column L O i (.inr t)) x =
      read (O t) (fun i => x (.inl i)) - x (.inr t) := by
  simp [read,Fintype.sum_sum_type,column,ite_mul,sub_eq_add_neg]

omit [Fintype J] in
theorem primal {x : I ⊕ T → ℕ} {q : ℕ} (h : Represents (column L O) target x q) :
    Strict L O (fun i => x (.inl i)) := by
  constructor
  · intro j
    have e := h.2 (.inl j)
    rw [equation,target,Sum.elim_inl,mul_zero] at e
    exact e
  · intro t
    have e := h.2 (.inr t)
    rw [output,target,Sum.elim_inr,mul_one] at e
    have := h.1
    omega

omit [Fintype I] in
theorem positive {g : J ⊕ T → ℤ} (h : Separates (column L O) target g) :
    ∃ t, 0 < g (.inr t) := by
  have e := h.1
  simp [dot,Fintype.sum_sum_type,target] at e
  by_contra! hn
  exact e.not_ge (Finset.sum_nonpos fun i _ => hn i)

omit [Fintype I] in
theorem nonnegative {g : J ⊕ T → ℤ} (h : Separates (column L O) target g) (t : T) :
    0 ≤ g (.inr t) := by
  have e := h.2 (.inr t)
  simpa [dot,Fintype.sum_sum_type,column,mul_ite] using e

omit [Fintype I] in
theorem coeff {g : J ⊕ T → ℤ} (h : Separates (column L O) target g) (i : I) :
    (∑ j, g (.inl j)*L j i) + (∑ t, g (.inr t)*O t i) ≤ 0 := by
  simpa [dot,Fintype.sum_sum_type,column] using h.2 (.inl i)

end VASS.Linear.Dual
