import Proofs.Upper.Joint.Model

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

namespace Local

variable {P : Sheet d} {n : Fin P.count → ℕ}


abbrev Vars (P : Sheet d) := (Fin d ⊕ Fin d) ⊕ (Fin d ⊕ Fin d) ⊕ Fin P.count
abbrev Rows (d : ℕ) := Fin d ⊕ Fin d ⊕ Fin d

def data (P : Sheet d) (x y : Stocking d) (n : Fin P.count → ℕ) : Vars P → ℕ :=
  Sum.elim (Sum.elim x (fun i => x i - P.start i))
    (Sum.elim (Sum.elim y (fun i => y i - P.finish i)) n)

def matrix (P : Sheet d) : Rows d → Vars P → ℤ
  | .inl i => Sum.elim (Sum.elim (one i) (-one i)) 0
  | .inr (.inl i) => Sum.elim 0 (Sum.elim (Sum.elim (one i) (-one i)) 0)
  | .inr (.inr i) => Sum.elim (Sum.elim (-one i) 0)
      (Sum.elim (Sum.elim (one i) 0) (-P.column i))

def left (v : Vars P → ℕ) (i : Fin d) := v (.inl (.inl i))
def right (v : Vars P → ℕ) (i : Fin d) := v (.inr (.inl (.inl i)))
def counts (v : Vars P → ℕ) (i : Fin P.count) := v (.inr (.inr i))

def code (P : Sheet d) (x y : Stocking d) (n : Fin P.count → ℕ) : Model d where
  X := Vars P
  R := Rows d
  finX := inferInstance
  finR := inferInstance
  row := matrix P
  old := data P x y n
  left i := .inl (.inl i)
  right i := .inr (.inl (.inl i))

theorem matrix_fits (hb : 0 < B) (h : P.Size B) : Fits B (matrix P) := by
  rintro (i|i|i) ((j|j)|(j|j)|j) <;>
    simp only [matrix,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg,Pi.zero_apply] <;>
    first | exact one_fits _ _ hb | exact Nat.zero_le _ | exact h.2.1 _ _

theorem read_start (i : Fin d) (v : Vars P → ℕ) :
    Linear.read (matrix P (.inl i)) v = (left v i : ℤ) - v (.inl (.inr i)) := by
  rw [matrix,read_pair,read_pair,read_neg,read_one,read_one,read_nil,add_zero,sub_eq_add_neg]
  rfl

theorem read_finish (i : Fin d) (v : Vars P → ℕ) :
    Linear.read (matrix P (.inr (.inl i))) v =
      (right v i : ℤ) - v (.inr (.inl (.inr i))) := by
  rw [matrix,read_pair,read_nil,zero_add,read_pair,read_pair,read_neg,
    read_one,read_one,read_nil,add_zero,sub_eq_add_neg]
  rfl

theorem read_balance (i : Fin d) (v : Vars P → ℕ) :
    Linear.read (matrix P (.inr (.inr i))) v =
      -(left v i : ℤ) + (right v i - Linear.read (P.column i) (counts v)) := by
  rw [matrix,read_pair,read_pair,read_neg,read_one,read_nil,add_zero,
    read_pair,read_pair,read_one,read_nil,add_zero,read_neg,sub_eq_add_neg]
  rfl

def rhs (P : Sheet d) : Rows d → ℤ
  | .inl i => P.start i
  | .inr (.inl i) => P.finish i
  | .inr (.inr i) => P.offset i

theorem exact_data (he : P.Equations x y n) (j : Rows d) :
    Linear.read (matrix P j) (data P x y n) = rhs P j := by
  rcases j with i|i|i
  · rw [read_start,rhs]
    change (x i : ℤ) - (↑(x i - P.start i) : ℤ) = _
    have := (he i).1
    omega
  · rw [read_finish,rhs]
    change (y i : ℤ) - (↑(y i - P.finish i) : ℤ) = _
    have := (he i).2.1
    omega
  · rw [read_balance,rhs]
    change -(x i : ℤ) + (y i - Linear.read (P.column i) n) = _
    have := (he i).2.2
    omega

theorem extract (he : P.Equations x y n) {v : Vars P → ℕ}
    (hs : (code P x y n).Same v) :
    P.Equations (left v) (right v) (counts v) := by
  have ha (j) : Linear.read (matrix P j) v = rhs P j := (hs j).trans (exact_data he _)
  intro i
  have h₁ := ha (.inl i)
  have h₂ := ha (.inr (.inl i))
  have h₃ := ha (.inr (.inr i))
  rw [read_start,rhs] at h₁
  rw [read_finish,rhs] at h₂
  rw [read_balance,rhs] at h₃
  omega

end Local
end VASS.Ordinary.Raw.Chain
