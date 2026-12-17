import Proofs.Upper.Linear.Read

/-! Floor samples of the segment from zero to an integral marking.
The error bound involves the input alone, even for very large markings. -/

namespace VASS.Linear

variable {I J : Type} {n k l : ℕ} (x : I → ℕ)

def sample (x : I → ℕ) (n k : ℕ) (i : I) := k*x i/n

theorem sample_mono (n : ℕ) (h : k ≤ l) (i : I) : sample x n k i ≤ sample x n l i :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem sample_le (hk : k < n) (i : I) : sample x n k i ≤ x i :=
  (sample_mono x n hk.le i).trans (Nat.mul_div_cancel_left _ (by omega : 0 < n)).le

theorem sample_lt (hk : k < n) {i : I} (hx : 0 < x i) : sample x n k i < x i := by
  apply (Nat.div_lt_iff_lt_mul (show 0 < n by omega)).mpr
  rw [Nat.mul_comm (x i)]
  exact Nat.mul_lt_mul_of_pos_right hk hx

theorem sample_strict (hn : 0 < n) (h : k < l) {i : I} (hx : n ≤ x i) :
    sample x n k i < sample x n l i := by
  apply le_trans _ (sample_mono x n h i)
  apply (Nat.le_div_iff_mul_le hn).mpr
  rw [Nat.succ_mul,Nat.succ_mul]
  unfold sample
  rw [Nat.mul_comm _ n]
  exact Nat.add_le_add (Nat.mul_div_le _ _) hx

variable [Fintype I]

theorem sample_identity (a : I → ℤ) (n k : ℕ) :
    (n : ℤ)*read a (sample x n k) =
    (k : ℤ)*read a x - read a (fun i => k*x i%n) := by
  apply eq_sub_iff_add_eq.mpr
  rw [← read_smul,← read_add,← read_smul]
  exact congrArg (read a) (funext fun i => Nat.div_add_mod _ _)

theorem sample_bound {M : ℕ} {a : I → ℤ} (ha : ∀ i, (a i).natAbs ≤ M)
    (hx : (read a x).natAbs ≤ M) (hk : k < n) :
    (read a (sample x n k)).natAbs ≤ (Fintype.card I + 1)*M := by
  have he := read_bound (x := fun i => k*x i%n) (N := n) ha
    (fun i => (Nat.mod_lt _ (by omega)).le)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  rw [← Int.natAbs_natCast n,← Int.natAbs_mul,Int.natAbs_natCast,sample_identity]
  apply le_trans (Int.natAbs_sub_le ..)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul hk.le hx) he) (by
    apply le_of_eq
    ring)

end VASS.Linear
