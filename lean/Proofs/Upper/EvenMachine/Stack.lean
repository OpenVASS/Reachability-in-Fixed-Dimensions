import Statements.EvenClock
import Proofs.Complexity.Numerical

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {b M Y i n j r s K x y z t u v : ℕ}

theorem Trace.more {t' : ℕ} (h : Trace b M Y z x r y t) (ht : t ≤ t') :
    Trace b M Y z x r y t' := by
  induction h generalizing t' with
  | refl => exact .refl
  | step hi hn _ ih =>
    cases t' with
    | zero => omega
    | succ t' => exact .step hi hn (ih (by omega))

theorem Trace.trans {a q : ℕ} (h : Trace b M Y z x r y t)
    (g : Trace b M Y r y a q u) : Trace b M Y z x a q (t+u) := by
  induction h with
  | refl => exact g.more (by omega)
  | step hi hn _ ih =>
    rw [Nat.succ_add]
    exact .step hi hn (ih g)

theorem copies_zero (b v r : ℕ) : copies b v r 0 = r := by
  simp [copies,sum]

theorem copies_succ (b v r l : ℕ) :
    copies b v r (l+1) = v + b*copies b v r l := by
  have e : sum (fun i => b^i*v) (l+1) = v + b*sum (fun i => b^i*v) l := by
    induction l with
    | zero => simp [sum]
    | succ l ih =>
      conv_rhs => rw [sum]
      rw [sum,ih,pow_succ',Nat.mul_add,
          ← Nat.mul_assoc b (b^l),Nat.add_assoc]
  unfold copies
  rw [e,pow_succ',Nat.mul_add b,← Nat.mul_assoc]
  omega

def push (b j r : ℕ) := (j + b*r) + 1

theorem pushed (b j r l : ℕ) :
    copies b (j+1) r (l+1) = push b j (copies b (j+1) r l) := by
  rw [copies_succ,push]
  omega

theorem push_lt (hj : j+1 < b) (hr : r < b^s) : push b j r < b^(s+1) := by
  rw [push,pow_succ']
  have := Nat.mul_le_mul_left b hr
  rw [Nat.mul_succ] at this
  omega

theorem copies_lt (hj : j+1 < b) (hr : r < b^s) (l : ℕ) :
    copies b (j+1) r l < b^(s+l) := by
  induction l with
  | zero => rwa [copies_zero]
  | succ l ih =>
    rw [pushed]
    exact push_lt hj ih

theorem pop (hj : j+1 < b) (r : ℕ) :
    (j+b*r)%b = j ∧ (j+b*r)/b = r := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : j < b),
    Nat.add_mul_div_left _ _ (by omega : 0 < b),Nat.div_eq_of_lt (by omega : j < b)]
  simp

theorem Trace.push_step (hj : j+1 < b) (hr : r < b^s) (hs : s+1 ≤ K)
    (hn : n ≤ Y)
    (h : Trace b (b^K) Y (if j = 0 then r else copies b j r (n+1))
      (if j = 0 then n+1 else n) z y t) :
    Trace b (b^K) Y (push b j r) n z y (t+1) := by
  have hlt : push b j r < b^K :=
    (push_lt hj hr).trans_le (Nat.pow_le_pow_right (by omega) hs)
  refine .step (Nat.lt_of_succ_lt hlt) hn ?_
  rw [nextStack,nextArg,(pop hj r).1,(pop hj r).2]
  exact h

end VASS.Ordinary.EvenMachine
