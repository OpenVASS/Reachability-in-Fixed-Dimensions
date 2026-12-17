import Statements.EvenTables
import Proofs.Upper.EvenMachine.Arithmetic

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X Y : Type} {V : (X → ℕ) → Prop} {U : (Y → ℕ) → Prop}
    {f g n b : X → ℕ} {P Q : X → Prop} {R : X × ℕ → Prop}
    {w : X → Word}

theorem digit_zero {b a : ℕ} (ha : a < b) (z : ℕ) :
    digit b (a+b*z) 0 = a := by
  rw [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem digit_succ {b a : ℕ} (ha : a < b) (z i : ℕ) :
    digit b (a+b*z) (i+1) = digit b z i := by
  rw [digit,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ha,Nat.zero_add,digit]

theorem row_exists {b l : ℕ} (f : Fin l → ℕ) (hf : ∀ i, f i < b) :
    ∃ z < b^l, ∀ i : Fin l, digit b z i = f i := by
  induction l with
  | zero => exact ⟨0,by simp,fun i => Fin.elim0 i⟩
  | succ l ih =>
    obtain ⟨z,hz,h⟩ := ih (Fin.tail f) (fun i => hf i.succ)
    refine ⟨f 0 + b*z,?_,?_⟩
    · calc
        _ < b + b*z := Nat.add_lt_add_right (hf 0) _
        _ = b*(z+1) := by rw [Nat.mul_succ,Nat.add_comm]
        _ ≤ b^(l+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_left _ hz
    · intro i
      cases i using Fin.cases with
      | zero => exact digit_zero (hf 0) z
      | succ i => exact (digit_succ (hf 0) z i).trans (h i)

theorem table_exists {b m l : ℕ} (_hb : 0 < b) (f : Fin m → Fin l → ℕ)
    (hf : ∀ i j, f i j < b) :
    ∃ z < (b^l)^m, ∀ (i : Fin m) (j : Fin l), table b l z i j = f i j := by
  choose rows hsmall hrows using fun i => row_exists (f i) (hf i)
  obtain ⟨z,hz,h⟩ := row_exists rows hsmall
  exact ⟨z,hz,fun i j => by rw [table,h,hrows]⟩

theorem table_lt {b : ℕ} (hb : 0 < b) (l z i j : ℕ) : table b l z i j < b :=
  Nat.mod_lt _ hb

theorem digit_calc {z i : X → ℕ}
    (hb : Computes 3 V b) (hz : Computes 3 V z) (hi : Computes 3 V i) :
    Computes 3 V (fun x => digit (b x) (z x) (i x)) :=
  remainder (quotient hz (hb.pow hi)) hb

theorem table_calc {l z i j : X → ℕ} (hb : Computes 3 V b) (hl : Computes 3 V l)
    (hz : Computes 3 V z) (hi : Computes 3 V i) (hj : Computes 3 V j) :
    Computes 3 V (fun x => table (b x) (l x) (z x) (i x) (j x)) :=
  digit_calc hb (digit_calc (hb.pow hl) hz hi) hj

theorem digit_tables : DigitTables :=
  ⟨fun _ _ _ => table_exists,fun _ l z i j hb => table_lt hb l z i j,
    fun _ _ _ _ _ _ => table_calc⟩

end VASS.Ordinary.EvenMachine
