import Proofs.Complexity.Streams
import Statements.EvenEncoding

/-! Bit lengths, division by positive numbers and bit access
use only arithmetic and bounded sums of arithmetic indicators. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X : Type} {k : ℕ} {V : (X → ℕ) → Prop} {n i : X → ℕ}

private theorem computed_le {a b : X → ℕ} (ha : Computes k V a) (hb : Computes k V b) :
    Computes k V (fun x => if a x ≤ b x then 1 else 0) := by
  have h : (fun x => 1 - (a x - b x)) = (fun x => if a x ≤ b x then 1 else 0) := by
    funext x
    split <;> omega
  exact h ▸ (Computes.const 1).sub (ha.sub hb)

private theorem initial_count (m n : ℕ) :
    sum (fun j => if j < m then 1 else 0) n = min m n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih]
    split <;> omega

private theorem computed_count {f : X → ℕ} (hn : Computes k V n) (hf : ∀ x, f x ≤ n x)
    (hbody : Computes k (index V) (fun z : X × ℕ => if z.2 < f z.1 then 1 else 0)) :
    Computes k V f := by
  have h : (fun x => sum (fun j => if j < f x then 1 else 0) (n x)) = f := by
    funext x
    exact (initial_count _ _).trans (min_eq_left (hf x))
  exact h ▸ hn.total hbody

theorem computed_size (hn : Computes k V n) : Computes k V (fun x => (n x).size) := by
  refine computed_count hn (fun x => Nat.size_le.mpr Nat.lt_two_pow_self) ?_
  simpa only [Nat.lt_size, Function.comp_apply] using
    (computed_le ((Computes.const 2).pow Computes.idx) hn.fst)

private theorem computed_division {b : X → ℕ} (hn : Computes k V n) (hb : Computes k V b)
    (hpos : ∀ x, 0 < b x) : Computes k V (fun x => n x / b x) := by
  refine computed_count hn (fun _ => Nat.div_le_self ..) ?_
  have hmul : Computes k (index V) (fun z : X × ℕ => (z.2 + 1) * b z.1) :=
    (Computes.idx.add (.const 1)).mul hb.fst
  have h : (fun z : X × ℕ => if (z.2 + 1) * b z.1 ≤ n z.1 then 1 else 0) =
      (fun z : X × ℕ => if z.2 < n z.1 / b z.1 then 1 else 0) := by
    funext z
    have hle : (z.2 + 1) * b z.1 ≤ n z.1 ↔ z.2 < n z.1 / b z.1 :=
      (Nat.le_div_iff_mul_le (hpos z.1)).symm
    simp only [hle]
  exact h ▸ computed_le hmul hn.fst

theorem computed_bit (hn : Computes k V n) (hi : Computes k V i) :
    Computes k V (fun x => ((n x).testBit (i x)).toNat) := by
  let q : X → ℕ := fun x => n x / 2 ^ i x
  have hq : Computes k V q :=
    computed_division hn ((Computes.const 2).pow hi) (fun _ => Nat.two_pow_pos _)
  have hhalf : Computes k V (fun x => q x / 2) :=
    computed_division hq (.const 2) (fun _ => by decide)
  simpa only [Nat.toNat_testBit, Nat.mod_eq_sub_mul_div, q] using
    hq.sub ((Computes.const 2).mul hhalf)

end VASS.Ordinary.EvenMachine
