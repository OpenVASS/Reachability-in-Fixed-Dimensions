import Statements.ReturnPrices
import Proofs.Upper.VisitRetention.Theorem
import Proofs.Upper.Ordered.Rows

namespace VASS.Ordinary.Travel.Pricing

open Linear.Timeline Matrix

variable {d L M H R C E k r h : ℕ} {I J K : Type}
  {Q : Query d J} {A : I → Arc d → ℤ} {F : Account I}
  {x : K → ℝ} {date : K → ℕ} {u v w z : List (Arc d)} {a : Arc d}

variable {a b : Arc d → ℤ} {s : ℤ}

@[simp] theorem reading_nil (a : Arc d → ℤ) : reading a [] = 0 := rfl

@[simp] theorem reading_cons (a : Arc d → ℤ) (e : Arc d) (u : List (Arc d)) :
    reading a (e::u) = a e + reading a u := by simp [reading]

@[simp] theorem reading_append (a : Arc d → ℤ) (u v : List (Arc d)) :
    reading a (u++v) = reading a u + reading a v := by simp [reading]

@[simp] theorem reading_copies (a : Arc d → ℤ) (u : List (Arc d)) (k : ℕ) :
    reading a (copies u k) = k * reading a u := by
  induction k with
  | zero => simp
  | succ k ih => rw [copies_succ,reading_append,ih];push_cast; ring

theorem reading_perm (a : Arc d → ℤ) (h : u.Perm v) : reading a u = reading a v :=
  (h.map a).sum_eq

@[simp] theorem reading_zero (w : List (Arc d)) :
    reading (fun _ => 0) w = 0 := by induction w <;> simp_all

@[simp] theorem reading_scale (s : ℤ) (a : Arc d → ℤ) (w : List (Arc d)) :
    reading (fun e => s*a e) w = s * reading a w := by
  induction w <;> simp_all [mul_add]

@[simp] theorem reading_neg (a : Arc d → ℤ) (w : List (Arc d)) :
    reading (fun e => -a e) w = -reading a w := by
  induction w <;> simp_all [add_comm]

@[simp] theorem reading_change (i : Fin d) (w : List (Arc d)) :
    reading (fun e => e.change i) w = effect w i := rfl

theorem reading_row (u : Row d) (w : List (Arc d)) :
    reading (fun e => Linear.Ordered.charge u e.change) w =
      Linear.Ordered.charge u (effect w) := by
  induction w with
  | nil => simp [Linear.Ordered.charge]
  | cons a w ih =>
    rw [reading_cons,ih]
    simp [Linear.Ordered.charge,effect_cons,mul_add,Finset.sum_add_distrib]

theorem Query.substitute.length (hs : Q.substitute r w) :
    w.length ≤ r * Q.word.length := by
  obtain ⟨u,hu⟩ := hs.2
  have := hu.length_eq
  rw [List.length_append,copies_length] at this
  omega

end VASS.Ordinary.Travel.Pricing
