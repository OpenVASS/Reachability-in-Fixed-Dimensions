import Statements.LogTraversal
import Proofs.Upper.Dyadic.Theorem
import Proofs.Upper.Rounding.Margin

namespace VASS.Ordinary.Raw.Dyadic

open Rounding
variable {d k F m D N r s a b j M U E : ℕ} {G T W w u v : List (Arc d)}
    {x y : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {t : ℕ → ℕ}

def delta (D r s a : ℕ) := amount D a s - amount D a r

theorem plus (hr : r ≤ s) (D a : ℕ) : amount D a r + delta D r s a = amount D a s :=
  Nat.add_sub_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right a hr))

theorem paid (hD : 0 < D) (hr : r ≤ s) (a : ℕ) :
    D * delta D r s a ≤ (s-r)*a + D := by
  have h₁ := (amount_bound hD a r).2
  have h₂ := (amount_bound hD a s).1
  rw [← plus hr, mul_add] at h₂
  rw [Nat.sub_mul]
  omega

def cum (D : ℕ) (n : I → ℕ) (r : ℕ) := fun i => amount D (n i) r
def take (D : ℕ) (n : I → ℕ) (r s : ℕ) := fun i => delta D r s (n i)

omit [Fintype I] in
theorem finish_counts (hD : 0 < D) (n : I → ℕ) :
    cum D n D = n := funext fun _ => amount_last hD _

theorem total_add (hr : r ≤ s) :
    total C (cum D n r) + total C (take D n r s) = total C (cum D n s) := by
  simp only [total,cum,take,← Finset.sum_add_distrib,← Nat.add_mul,plus hr]

theorem volume_add (hr : r ≤ s) (l : Fin d) :
    volume C (cum D n r) l + volume C (take D n r s) l = volume C (cum D n s) l := by
  simp only [volume,cum,take,← Finset.sum_add_distrib,← add_mul,← Nat.cast_add,plus hr]

theorem total_interval (hD : 0 < D) (hr : r ≤ s) (C : I → List (Arc d)) (n : I → ℕ) :
    D*total C (take D n r s) ≤ (s-r)*total C n + D*single C := by
  rw [total,total,single,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (paid hD hr _)

theorem interval_cost (hD : 0 < D) (hr : r ≤ s)
    (ht : T.length ≤ k) (hs : single C ≤ k) (hm : total C n ≤ 2^m)
    (hw : w.length = T.length + total C (take D n r s)) (hk : 0 < k) :
    D*(w.length*k) ≤ (D*2 + (s-r)*2^m)*(k*k) := by
  have h₁ := (total_interval hD hr C n).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ hs))
  have h₂ := Nat.mul_le_mul_left D ht
  have h₃ := Nat.le_mul_of_pos_right ((s-r)*2^m) hk
  rw [← mul_assoc,hw,mul_add,← mul_assoc (D*2+_),add_mul (D*2),mul_assoc D 2 k,
    two_mul,mul_add]
  exact Nat.mul_le_mul_right _ (by omega)

end VASS.Ordinary.Raw.Dyadic
