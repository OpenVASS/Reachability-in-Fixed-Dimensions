import Proofs.Upper.EvenHard.Bits

import Mathlib.Data.List.GetD

/-! Write a magnitude by emitting its least significant bit first
and appending the terminator after the last bit. -/
namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X : Type} {k : ℕ} {V : (X → ℕ) → Prop} {n : X → ℕ}

private theorem digits_eq_concat (w : Word) :
    digits w = concat (fun i => [true, w.getI i]) w.length ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [digits, List.length_cons, concat_succ]
    simp only [List.getI_cons_zero, List.getI_cons_succ, List.cons_append, List.nil_append]
    rw [← ih]

private theorem testBit_eq_getI (n i : ℕ) : n.testBit i = n.bits.getI i := by
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb]
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero, Nat.bit_val, Nat.add_mod]
    | succ i => simpa only [Nat.testBit_bit_succ, List.getI_cons_succ] using ih i

private theorem magnitude_eq_concat (n : ℕ) :
    magnitude n = concat (fun i => [true, n.testBit i]) n.size ++ [false] := by
  simpa only [magnitude, Nat.size_eq_bits_len, testBit_eq_getI] using
    digits_eq_concat n.bits

theorem written_magnitude (hn : Computes k V n) :
    Written k V (fun x => magnitude (n x)) := by
  have hb : Computes k (index V) (fun z : X × ℕ => ((n z.1).testBit z.2).toNat) :=
    computed_bit hn.fst Computes.idx
  have hw : Written k (index V) (fun z : X × ℕ => [true, (n z.1).testBit z.2]) := by
    refine ⟨Computes.const 2, ?_⟩
    simpa only [payload, Nat.mul_zero, Nat.zero_add, Bool.toNat_true] using
      (((Computes.const 2).mul hb).add (Computes.const 1))
  simpa only [magnitude_eq_concat] using
    (Written.over (computed_size hn) hw).append (Written.const [false])

end VASS.Ordinary.EvenMachine
