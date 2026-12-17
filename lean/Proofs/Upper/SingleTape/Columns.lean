import Proofs.Upper.SingleTape.Focus
import Proofs.Transducer.Steps

/-! The cells left of the input store interleaved unary columns.
An all-zero row sits between the input and the first data row. -/

namespace VASS.SingleTape

open Function Printer

def addr (r i j : ℕ) := i + (j+1)*(r+1)

theorem addr_first (r i : ℕ) : addr r i 0 = i+r+1 := by simp [addr,Nat.add_assoc]

theorem addr_succ (r i j : ℕ) : addr r i (j+1) = addr r i j + (r+1) := by
  simp [addr,Nat.succ_mul,Nat.add_assoc]

theorem addr_ge (r i j : ℕ) : r < addr r i j := by
  unfold addr
  rw [Nat.succ_mul]
  omega

theorem addr_inj {r i k j l : ℕ} (hi : i ≤ r) (hk : k ≤ r)
    (he : addr r i j = addr r k l) : i = k ∧ j = l := by
  have eq := congrArg (· % (r+1)) he
  simp only [addr,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)] at eq
  subst k
  exact ⟨rfl,Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r)
    (Nat.add_left_cancel (show i + (j+1)*(r+1) = i + (l+1)*(r+1) from he)))⟩

structure Columns (r : ℕ) (v : Reg) (x : Strip) : Prop where
  guard : ∀ i, i ≤ r → x.left i = false
  read : ∀ i, i ≤ r → ∀ j, x.left (addr r i j) = decide (j < v i)

variable {r i n : ℕ} {x : Strip} {v : Reg}

theorem columns_initial (r : ℕ) (u : Side) :
    Columns r (fun _ => 0) ⟨blank,u⟩ := by
  exact ⟨fun _ _ => rfl,fun _ _ j => by simp [blank]⟩

theorem Columns.replace (h : Columns r v x) (hi : i ≤ r) (m n : ℕ) (b : Bool)
    (he : ∀ j, decide (j < n) = if j = m then b else decide (j < v i)) :
    Columns r (update v i n) (put x (addr r i m) b) := by
  constructor
  · intro k hk
    change update x.left (addr r i m) b k = false
    rw [update_of_ne (Nat.ne_of_lt (hk.trans_lt (addr_ge _ _ _))),h.guard k hk]
  intro k hk j
  change update x.left (addr r i m) b (addr r k j) = _
  by_cases hki : k = i
  · subst k
    rw [update_self,he]
    by_cases hj : j = m
    · subst j
      simp
    rw [if_neg hj,update_of_ne (fun h => hj (addr_inj hi hi h).2),h.read i hi]
  rw [update_of_ne (fun he => hki (addr_inj hk hi he).1),update_of_ne hki,h.read k hk]

theorem Columns.inc (h : Columns r v x) (hi : i ≤ r) :
    Columns r (update v i (v i+1)) (put x (addr r i (v i)) true) := by
  apply h.replace hi
  intro j
  split <;> simp_all only [decide_eq_true_eq,decide_eq_decide] <;> omega

theorem Columns.dec (h : Columns r v x) (hi : i ≤ r) (hn : v i = n+1) :
    Columns r (update v i n) (put x (addr r i n) false) := by
  apply h.replace hi
  intro j
  split <;> simp_all only [decide_eq_false_iff_not,decide_eq_decide] <;> omega

end VASS.SingleTape
