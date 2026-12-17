import Proofs.Upper.EvenMachine.Tests

/-! Division counts positive multiples. The size of a binary
field counts powers of two. These counts need only the original
argument as summation bound, including at zero. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X Y : Type} {V : (X → ℕ) → Prop} {U : (Y → ℕ) → Prop}
    {f g n b : X → ℕ} {P Q : X → Prop} {R : X × ℕ → Prop}
    {w : X → Word}

theorem sum_segment (m n : ℕ) : sum (fun i => if i < m then 1 else 0) n = min m n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,ih]
    split <;> omega

theorem counted (hn : Computes 3 V n) (hb : ∀ x, f x ≤ n x)
    (h : Test (index V) (fun z => z.2 < f z.1)) : Computes 3 V f := by
  have he : (fun x => sum (fun i => if i < f x then 1 else 0) (n x)) = f := by
    funext x
    exact (sum_segment ..).trans (min_eq_left (hb x))
  exact he ▸ hn.total h.indicator

theorem quotient (hn : Computes 3 V n) (hb : Computes 3 V b) :
    Computes 3 V (fun x => n x / b x) := by
  apply counted hn fun x => Nat.div_le_self ..
  have h := (Test.lt (.const 0) hb.fst).and
    (Test.le ((Computes.idx.add (.const 1)).mul hb.fst) hn.fst)
  refine h.iff ?_
  intro z
  change 0 < b z.1 ∧ (z.2+1)*b z.1 ≤ n z.1 ↔ z.2 < n z.1 / b z.1
  rcases (b z.1).eq_zero_or_pos with hz|hz
  · simp [hz]
  · rw [and_iff_right hz,← Nat.le_div_iff_mul_le hz]
    rfl

theorem remainder (hn : Computes 3 V n) (hb : Computes 3 V b) :
    Computes 3 V (fun x => n x % b x) := by
  simpa only [Nat.mod_eq_sub_mul_div] using hn.sub (hb.mul (quotient hn hb))

theorem bit_size (hn : Computes 3 V n) : Computes 3 V (fun x => (n x).size) := by
  refine counted hn (fun x => Nat.size_le.mpr (Nat.lt_two_pow_self)) ?_
  exact (Test.le ((Computes.const 2).pow .idx) hn.fst).iff fun _ => Nat.lt_size.symm

theorem arithmetic_tests : ArithmeticTests := by
  intro X V n g t u ht hu
  have hn : Computes 3 V n := ⟨t,ht⟩
  have hg : Computes 3 V g := ⟨u,hu⟩
  exact ⟨quotient hn hg,remainder hn hg,bit_size hn,
    fun _ hp => ⟨Test.some_lt hn hp,Test.all_lt hn hp⟩⟩

end VASS.Ordinary.EvenMachine
