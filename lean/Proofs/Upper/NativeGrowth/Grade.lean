import Statements.NativeGrowth
import Proofs.Complexity.Bounds

/-! Keep the base fixed through a recurrence. Squaring a majorant
pays for either the sum or product of two smaller quantities. -/

namespace VASS.Ordinary.Travel

variable {N h k e a b c d L V M n m X : ℕ}


structure Thin (N h a : ℕ) : Prop where
  base : 2 ≤ N
  size : a ≤ N^(2^h)

namespace Thin

theorem basic (hN : 2 ≤ N) (ha : a ≤ N) : Thin N h a :=
  ⟨hN,ha.trans (Nat.le_self_pow (by positivity) _)⟩

theorem mono (ha : Thin N h a) (he : h ≤ k) : Thin N k a :=
  ⟨ha.base,ha.size.trans (Nat.pow_le_pow_right (by have := ha.base;omega)
    (Nat.pow_le_pow_right (by decide) he))⟩

theorem lower (ha : Thin N h a) (he : b ≤ a) : Thin N h b :=
  ⟨ha.base,he.trans ha.size⟩

theorem one (ha : Thin N h a) : Thin N h 1 := basic ha.base (by have := ha.base;omega)

theorem two (ha : Thin N h a) : Thin N h 2 := basic ha.base ha.base

theorem square (N h : ℕ) :
    N^(2^(h+1)) = N^(2^h) * N^(2^h) := by
  rw [pow_succ (2 : ℕ),pow_mul,pow_two]

theorem mul (ha : Thin N h a) (hb : Thin N k b) : Thin N (max h k + 1) (a*b) := by
  refine ⟨ha.base,?_⟩
  have hu := ha.mono (le_max_left h k)
  have hv := hb.mono (le_max_right h k)
  rw [square]
  exact Nat.mul_le_mul hu.size hv.size

theorem add (ha : Thin N h a) (hb : Thin N k b) : Thin N (max h k + 1) (a+b) := by
  refine ⟨ha.base,?_⟩
  have hu := ha.mono (le_max_left h k)
  have hv := hb.mono (le_max_right h k)
  rw [square]
  exact (Nat.add_le_add hu.size hv.size).trans
    (by rw [← two_mul];exact Nat.mul_le_mul_right _ hu.two.size)

theorem inc (ha : Thin N h a) : Thin N (h+1) (a+1) :=
  (ha.add ha.one).mono (by omega)

theorem pow (ha : Thin N h a) (he : b ≤ 2^k) : Thin N (h+k) (a^b) := by
  refine ⟨ha.base,?_⟩
  rw [pow_add,pow_mul]
  have := ha.base
  exact (Nat.pow_le_pow_left ha.size _).trans (Nat.pow_le_pow_right (by positivity) he)

theorem raise (ha : Thin N h a) (b : ℕ) : Thin N (h+b) (a^b) :=
  ha.pow ((Nat.le_succ _).trans (pow_two_ge _))

end Thin
end VASS.Ordinary.Travel
