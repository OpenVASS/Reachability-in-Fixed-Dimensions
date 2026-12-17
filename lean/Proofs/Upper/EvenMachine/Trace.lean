import Proofs.Upper.EvenMachine.Stack

/-! Evaluate a single pending task above an arbitrary suffix.
The capacity constraint reserves room for Y+1 more digits per
level. Repeating l tasks costs the sum of their argument gains
times j+1, by telescoping. -/

namespace VASS.Ordinary.EvenMachine

open Function

variable {b M Y n j r s K x y z t u l : ℕ}

def Executes (b K Y j : ℕ) :=
  ∀ {s r n : ℕ}, r < b^s → s+1+j*(Y+1) ≤ K → F j n ≤ Y →
    Trace b (b^K) Y (push b j r) n r (F j n) ((j+1)*(F j n-n))

theorem repeat_tasks (hj : j+1 < b) (he : Executes b K Y j)
    (hr : r < b^s) (hk : s+l+j*(Y+1) ≤ K) (hy : (F j)^[l] n ≤ Y) :
    Trace b (b^K) Y (copies b (j+1) r l) n r ((F j)^[l] n)
      ((j+1)*((F j)^[l] n-n)) := by
  induction l generalizing n with
  | zero =>
    rw [copies_zero]
    exact .refl
  | succ l ih =>
    rw [pushed,iterate_succ_apply] at *
    have h₁ : F j n ≤ (F j)^[l] (F j n) :=
      iterate_nat_le (le_F j) (Nat.zero_le l) _
    have a := he (copies_lt hj hr l) (by omega) (h₁.trans hy)
    have q := ih (n := F j n) (by omega) hy
    apply (a.trans q).more
    rw [← Nat.mul_add]
    have := le_F j n
    exact Nat.mul_le_mul_left _ (by omega)

theorem executes (hj : j+1 < b) : Executes b K Y j := by
  induction j with
  | zero =>
    intro s r n hr hk hy
    have h := Trace.push_step (K := K) (Y := Y) (z := r) (y := n+1) (t := 0) hj hr
      (by omega) ((le_F _ _).trans hy) (by simp; exact .refl)
    simpa [F] using h
  | succ j ih =>
    intro s r n hr hk hy
    have hg := F_ge (j+1) n
    have hn : n ≤ Y := by omega
    rw [Nat.succ_mul j] at hk
    have h := repeat_tasks (by omega : j+1 < b) (ih (by omega)) hr (by omega)
      (show (F j)^[n+1] n ≤ Y from hy)
    have e := Trace.push_step (K := K) hj hr (by omega) hn
      (n := n) (z := r) (y := F (j+1) n) (t := (j+1)*(F (j+1) n-n))
      (by simp only [Nat.succ_ne_zero,if_false]; exact h)
    apply e.more
    rw [Nat.succ_mul (j+1)]
    omega

theorem clock_trace : ClockTrace := by
  intro k x
  have h := executes (K := (k+1)*(F k x+1)) (Y := F k x)
    (Nat.lt_succ_self (k+1)) (s := 0) (r := 0) (n := x) (by simp)
    (by rw [Nat.succ_mul]; omega) le_rfl
  simpa only [push,Nat.mul_zero,Nat.add_zero] using h

end VASS.Ordinary.EvenMachine
