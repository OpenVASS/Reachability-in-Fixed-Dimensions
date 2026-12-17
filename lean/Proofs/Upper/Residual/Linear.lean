import Statements.Residual
import Proofs.Upper.LowGroups.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Matrix

variable {d L H T M R m n q r k B : ℕ} {I J : Type}
  {Q : Query d J} {A : I → Arc d → ℤ} {p : I → ℝ} {σ b : ℝ}
  {u v w y z t : List (Arc d)} {bs zs : List (List (Arc d))}

theorem readings_perm (A : I → Arc d → ℤ) (h : u.Perm w) :
    readings A u = readings A w :=
  funext fun i => congrArg Int.cast (reading_perm (A i) h)

@[simp] theorem readings_nil (A : I → Arc d → ℤ) : readings A [] = 0 := by
  ext i; simp [readings]

@[simp] theorem readings_append (A : I → Arc d → ℤ) (u w : List (Arc d)) :
    readings A (u ++ w) = readings A u + readings A w := by
  ext i; simp [readings]

@[simp] theorem readings_copies (A : I → Arc d → ℤ) (w : List (Arc d)) (q : ℕ) :
    readings A (copies w q) = (q:ℝ) • readings A w := by
  ext i; simp [readings]

variable [Fintype I]

theorem reserve_perm (A : I → Arc d → ℤ) (p : I → ℝ) (σ b : ℝ) (m : ℕ) (h : u.Perm w) :
    reserve A p σ b m u = reserve A p σ b m w := by
  rw [reserve,value,readings_perm A h,h.length_eq]; rfl

theorem reserve_append (A : I → Arc d → ℤ) (p : I → ℝ) (σ b : ℝ)
    (m n : ℕ) (u w : List (Arc d)) :
    reserve A p σ b (m+n) (u++w) = reserve A p σ b m u + reserve A p σ b n w := by
  simp only [reserve,value,readings_append,dotProduct_add,List.length_append,Nat.cast_add]
  ring

theorem reserve_copies (A : I → Arc d → ℤ) (p : I → ℝ) (σ b : ℝ)
    (m : ℕ) (w : List (Arc d)) (q : ℕ) :
    reserve A p σ b (q*m) (copies w q) = q * reserve A p σ b m w := by
  simp only [reserve,value,readings_copies,dotProduct_smul,smul_eq_mul,copies_length,Nat.cast_mul]
  ring

theorem reserve_mixture (A : I → Arc d → ℤ) (p : I → ℝ) (σ b : ℝ)
    (m k r : ℕ) (w z : List (Arc d)) :
    reserve A p σ b ((k+1+k*r)*m) (mixture w z k r) =
      (k+1:ℝ) * reserve A p σ b m w + k*r * reserve A p σ b m z := by
  rw [mixture,Nat.add_mul,reserve_append,reserve_copies,reserve_copies]
  push_cast
  rfl

end VASS.Ordinary.Travel.Pricing
