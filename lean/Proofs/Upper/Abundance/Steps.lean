import Statements.Abundance
import Proofs.Upper.Dual.Alternative

namespace VASS.Linear.Margin

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {x : I → ℕ} {A : J → I → ℤ} {M B R t : ℕ}

def changes (A : J → I → ℤ) (x : I → ℕ) (K : ℕ) (j : J) : I ⊕ I → ℤ :=
  Sum.elim (A j) (fun i => if K ≤ x i then -A j i else 0)

def demand (i : I) (a : I ⊕ I) : ℤ := if a = Sum.inl i then 1 else 0

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem fits (h : Fits M A) (x : I → ℕ) (K : ℕ) :
    Fits (M+1) (changes A x K) := by
  rintro j (i|i)
  · exact Nat.le_succ_of_le (h j i)
  · simp only [changes,Sum.elim_inr]
    split
    · rw [Int.natAbs_neg];exact Nat.le_succ_of_le (h j i)
    · simp

omit [Fintype I] in
theorem fits_unit (M : ℕ) : Fits (M+1) (demand (I := I)) := by
  intro i a
  unfold demand
  split <;> simp

def takeBack (x : I → ℕ) (K : ℕ) (v : I ⊕ I → ℕ) (i : I) :=
  if K ≤ x i then v (.inr i) else 0

omit [DecidableEq I] [Fintype J] in
theorem cancel {K : ℕ} {v : I ⊕ I → ℕ} (h : Kernel (changes A x K) v) (j : J) :
    read (A j) (fun i => v (.inl i)) = read (A j) (takeBack x K v) := by
  have he := h j
  rw [read,Fintype.sum_sum_type] at he
  apply sub_eq_zero.mp
  rw [read,read,← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib] at he
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) he
  simp only [changes,takeBack,Sum.elim_inl,Sum.elim_inr]
  split <;> simp [sub_eq_add_neg]

omit [Fintype J] in
theorem step {v : I ⊕ I → ℕ}
    (h : Strict (changes A x (t*R)) demand v) (hv : Bounded R v) (hb : R ≤ B) :
    ∃ y : I → ℕ, (∀ j, read (A j) y = read (A j) x) ∧
      ∀ i, t ≤ y i ∧ y i ≤ x i + t*B ∧ x i ≤ y i + t*B := by
  let r := takeBack x (t*R) v
  have hr (i) : t*r i ≤ x i ∧ t*r i ≤ t*B := by
    have hi := Nat.mul_le_mul_left t (hv (.inr i))
    have he := Nat.mul_le_mul_left t hb
    simp only [r,takeBack]
    split
    · omega
    · simp
  refine ⟨fun i => (x i - t*r i) + t*v (.inl i),fun j => ?_,fun i => ?_⟩
  · rw [read_add,read_sub _ (fun i => (hr i).1),read_smul,read_smul,cancel h.1]
    exact sub_add_cancel _ _
  · have ha : 0 < v (.inl i) := by simpa [read,demand] using h.2 i
    have := Nat.le_mul_of_pos_right t ha
    have := Nat.mul_le_mul_left t ((hv (.inl i)).trans hb)
    have := hr i
    dsimp only
    omega

end VASS.Linear.Margin
