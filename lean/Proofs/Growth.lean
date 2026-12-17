import Statements.Hierarchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Growth comparison for the exact schedule, §8.1. -/

namespace VASS

open Function

/-- Argument of the exact exponential step. -/
def G (z : ℕ) := 8 * (z + 2) * 2^z - 2

def offset (κ j : ℕ) := if j = 0 then 1 else κ

/-- The subscript here starts at zero. Thus H κ 0 is H₁ in the paper. -/
def H (κ : ℕ) : ℕ → ℕ → ℕ
  | 0 => G
  | j+1 => fun v => (H κ j)^[v + offset κ j] 0

def tower (h : ℕ) := (fun n : ℕ => 2^n)^[h] 1

theorem iter_grows {f : ℕ → ℕ} {a : ℕ} (h : ∀ x, x+a ≤ f x) (m x : ℕ) :
    x + a*m ≤ f^[m] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply',Nat.mul_succ]
    have := h (f^[m] x)
    omega

theorem iter_sim {f g : ℕ → ℕ} {a : ℕ}
    (h : ∀ ⦃x v⦄, a*x ≤ v → a*g x ≤ f v) {x v} (hv : a*x ≤ v) (m : ℕ) :
    a*g^[m] x ≤ f^[m] v := by
  induction m with
  | zero => exact hv
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact h ih

theorem F_ge (k v : ℕ) : v + 1 ≤ F k v := by
  induction k generalizing v with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [F]
    dsimp only
    have := iter_grows ih (v+1) v
    omega

theorem pad_ge (k c n : ℕ) : n+c ≤ pad k c n := by
  unfold pad
  have := iter_grows (F_ge (k-1)) c (n+c)
  omega

theorem F_one (x : ℕ) : F 1 x = 2*x + 1 := by
  have hx : ∀ n : ℕ, Nat.succ^[n] x = x+n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih]; rfl
  rw [F,F]
  dsimp only
  rw [hx]
  omega

theorem F_two (x : ℕ) : F 2 x + 1 = (x+1)*2^(x+1) := by
  have hx : ∀ n : ℕ, (F 1)^[n] x + 1 = (x+1)*2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',F_one,pow_succ,← Nat.mul_assoc,← ih]
      omega
  rw [F]
  exact hx _

theorem pow_two_ge (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem H_grows {κ : ℕ} (hk : 1 ≤ κ) (j v : ℕ) : v+4 ≤ H κ j v := by
  induction j generalizing v with
  | zero =>
    rw [H,G]
    have h := Nat.mul_le_mul_left (8*(v+2)) (show 1 ≤ 2^v from
      le_trans (Nat.succ_pos _) (pow_two_ge _))
    omega
  | succ j ih =>
    rw [H]
    dsimp only
    have := iter_grows ih (v + offset κ j) 0
    have h : 1 ≤ offset κ j := by unfold offset; split <;> omega
    omega

theorem H_ge {κ : ℕ} (hk : 1 ≤ κ) (j : ℕ) :
    ∀ ⦃x v⦄, 4*x ≤ v → 4 * F (j+2) x ≤ H κ j v := by
  induction j with
  | zero =>
    intro x v hv
    rw [H,G]
    have hp : (x+1)*2^x ≤ (v+2)*2^v :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have hx := F_two x
    rw [pow_succ,← Nat.mul_assoc] at hx
    rw [Nat.mul_assoc 8,Nat.zero_add]
    omega
  | succ j ih =>
    intro x v hv
    rw [H]
    dsimp only
    have ho : 1 ≤ offset κ j := by unfold offset; split <;> omega
    have hb : x+1+x ≤ v + offset κ j := by omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hb
    have it := iter_grows (H_grows hk j) (x+m) 0
    have hi : 4*x ≤ (H κ j)^[x+m] 0 := by omega
    rw [hm,Nat.add_assoc (x+1),iterate_add_apply]
    exact iter_sim ih hi (x+1)

theorem final_growth {κ : ℕ} (hk : 1 ≤ κ) (m a : ℕ) :
    4 * F (m+4) a ≤ (H κ (m+1))^[a+1] (4*a) :=
  iter_sim (H_ge hk (m+1)) le_rfl (a+1)

theorem tower_succ (n : ℕ) : tower (n+1) = 2^(tower n) :=
  iterate_succ_apply' _ _ _

theorem tower_ge (n : ℕ) : n+1 ≤ tower n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tower_succ]
    have := pow_two_ge (tower n)
    omega

theorem F2_tower {x h : ℕ} (hx : x ≤ tower h) :
    F 2 x ≤ tower (h+3) := by
  have ha := F_two x
  have hb : (x+1)*2^(x+1) ≤ 2^x * 2^(x+1) :=
    Nat.mul_le_mul_right _ (pow_two_ge _)
  rw [← pow_add] at hb
  have hc : x + (x+1) ≤ tower (h+2) := by
    rw [tower_succ,tower_succ]
    have hh := pow_two_ge (tower h)
    have hi := Nat.pow_le_pow_right (n := 2) (by decide) hh
    rw [pow_succ] at hi
    omega
  rw [tower_succ]
  exact le_trans (by omega : F 2 x ≤ 2^(x+(x+1))) (Nat.pow_le_pow_right (by decide) hc)

theorem tower_growth (a : ℕ) : 4 * F 3 a ≤ tower (a + 3*(a+1) + 2) := by
  have hx : ∀ j, (F 2)^[j] a ≤ tower (a+3*j) := by
    intro j
    induction j with
    | zero =>
      simp only [iterate_zero_apply,Nat.mul_zero,Nat.add_zero]
      exact le_trans (Nat.le_succ a) (tower_ge _)
    | succ j ih =>
      rw [iterate_succ_apply', Nat.mul_succ,← Nat.add_assoc]
      exact F2_tower ih
  have h : F 3 a ≤ tower (a+3*(a+1)) := hx (a+1)
  let t := tower (a+3*(a+1))
  have ht : 4*t ≤ 2^(2^t) := by
    have h1 : t+2 ≤ 2^t := by
      have ht' : 2 ≤ t := by unfold t; have := tower_ge (a + 3*(a+1)); omega
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le ht'
      rw [hm,pow_add]
      have := pow_two_ge m
      norm_num
      omega
    have hi := Nat.pow_le_pow_right (n := 2) (by decide) h1
    rw [pow_add] at hi
    have := pow_two_ge t
    norm_num at hi
    omega
  rw [tower_succ,tower_succ]
  exact le_trans (Nat.mul_le_mul_left 4 h) ht

end VASS
