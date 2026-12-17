import Statements.TapeCode
import Proofs.Upper.Joint.Local

namespace VASS.Ordinary.Raw.Reward.Layers.Panel

open Chain Linear Journey
variable {d N R B : ℕ} {P : Panel d} {X Y : Stocking d} {z : Key → ℕ}

abbrev Vars (d : ℕ) := (Fin d ⊕ Fin d) ⊕ (Fin d ⊕ Fin d) ⊕ Key
abbrev Rows (d : ℕ) := Fin d ⊕ Fin d ⊕ Fin d

def data (P : Panel d) (X Y : Stocking d) (z : Key → ℕ) : Vars d → ℕ :=
  Sum.elim (Sum.elim X (fun i => ((X i : ℤ) - (P.entry i).val z).toNat))
    (Sum.elim (Sum.elim Y (fun i => ((Y i : ℤ) - (P.exit i).val z).toNat)) z)

def matrix (P : Panel d) : Rows d → Vars d → ℤ
  | .inl i => Sum.elim (Sum.elim (one i) (-one i)) (Sum.elim 0 (-(P.entry i).weights))
  | .inr (.inl i) => Sum.elim 0
      (Sum.elim (Sum.elim (one i) (-one i)) (-(P.exit i).weights))
  | .inr (.inr i) => Sum.elim (Sum.elim (-one i) 0)
      (Sum.elim (Sum.elim (one i) 0) (-(P.move i).weights))

def input (v : Vars d → ℕ) (i : Fin d) := v (.inl (.inl i))
def output (v : Vars d → ℕ) (i : Fin d) := v (.inr (.inl (.inl i)))
def values (v : Vars d → ℕ) (k : Key) := v (.inr (.inr k))

def code (P : Panel d) (X Y : Stocking d) (z : Key → ℕ) : Model d where
  X := Vars d
  R := Rows d
  finX := inferInstance
  finR := inferInstance
  row := matrix P
  old := data P X Y z
  left i := .inl (.inl i)
  right i := .inr (.inl (.inl i))

theorem fits (hb : 0 < B) (h : P.Small B) : Fits B (matrix P) := by
  rintro (i|i|i) ((j|j)|(j|j)|j) <;>
    simp only [matrix,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg,Pi.zero_apply] <;>
    first | exact one_fits _ _ hb | exact Nat.zero_le _ | exact (h i).1.2 j
          | exact (h i).2.1.2 j | exact (h i).2.2.2 j

theorem entry_eq (i : Fin d) (v : Vars d → ℕ) :
    Linear.read (matrix P (.inl i)) v = (input v i : ℤ) - v (.inl (.inr i)) -
      Linear.read (P.entry i).weights (values v) := by
  rw [matrix,read_pair,read_pair,read_neg,read_one,read_one,read_pair,
    read_nil,zero_add,read_neg,sub_eq_add_neg,sub_eq_add_neg]
  rfl

theorem exit_eq (i : Fin d) (v : Vars d → ℕ) :
    Linear.read (matrix P (.inr (.inl i))) v =
      (output v i : ℤ) - v (.inr (.inl (.inr i))) - Linear.read (P.exit i).weights (values v) := by
  rw [matrix,read_pair,read_nil,zero_add,read_pair,read_pair,read_neg,
    read_one,read_one,read_neg,sub_eq_add_neg,sub_eq_add_neg]
  rfl

theorem move_eq (i : Fin d) (v : Vars d → ℕ) :
    Linear.read (matrix P (.inr (.inr i))) v =
      -(input v i : ℤ) + (output v i - Linear.read (P.move i).weights (values v)) := by
  rw [matrix,read_pair,read_pair,read_neg,read_one,read_nil,add_zero,
    read_pair,read_pair,read_one,read_nil,add_zero,read_neg,sub_eq_add_neg]
  rfl

end VASS.Ordinary.Raw.Reward.Layers.Panel
