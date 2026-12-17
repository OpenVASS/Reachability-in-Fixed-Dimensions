import Proofs.Upper.SingleTape.Jump
import Mathlib.Logic.Function.Basic

/-! Absolute locations in the region to the left of the input.
Location i of the left half is i+1 steps from the input head. -/

namespace VASS.SingleTape

open Function

def focus (x : Strip) (n : ℕ) : Strip :=
  ⟨fun i => x.left (n+i), fun i => if i < n then x.left (n-1-i) else x.right (i-n)⟩

def put (x : Strip) (i : ℕ) (b : Bool) : Strip :=
  ⟨update x.left i b,x.right⟩

@[simp] theorem focus_zero (x : Strip) : focus x 0 = x := by
  simp [focus]

@[simp] theorem focus_read (x : Strip) (n : ℕ) :
    (focus x (n+1)).right 0 = x.left n := by simp [focus]

theorem focus_left (x : Strip) (n : ℕ) :
    (focus x n).move ((focus x n).right 0) false = focus x (n+1) := by
  simp only [Strip.move,Bool.false_eq_true,if_false,focus]
  congr 1
  · funext i
    simp only [pop]
    rw [show n+(i+1) = n+1+i by omega]
  · funext i
    cases i with
    | zero => simp [push]
    | succ i =>
      cases i with
      | zero =>
        simp only [push]
        split <;> split <;> first | rfl | omega | (congr 1; omega)
      | succ i =>
        simp only [push,pop]
        split <;> split <;> first | rfl | omega | (congr 1; omega)

theorem focus_right_write (x : Strip) (i : ℕ) (b : Bool) :
    (focus x (i+1)).move b true = focus (put x i b) i := by
  simp only [Strip.move,if_true,focus,put]
  congr 1
  · funext j
    cases j with
    | zero => simp [push]
    | succ j =>
      simp only [push,update_of_ne (by omega : i+(j+1) ≠ i)]
      rw [show i+1+j = i+(j+1) by omega]
  · funext j
    simp only [pop]
    by_cases h : j < i
    · rw [if_pos (by omega),if_pos h,update_of_ne (by omega : i-1-j ≠ i)]
      congr 1
      omega
    rw [if_neg (by omega),if_neg h]
    congr 1
    omega

theorem focus_right (x : Strip) (i : ℕ) :
    (focus x (i+1)).move ((focus x (i+1)).right 0) true = focus x i := by
  rw [focus_read,focus_right_write]
  simp [put]

theorem slide_left (x : Strip) (i j : ℕ) :
    slide (focus x i) false j = focus x (i+j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [slide,focus_left,ih,show i+1+j = i+(j+1) by omega]

theorem slide_right (x : Strip) (i j : ℕ) :
    slide (focus x (i+j)) true j = focus x i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [slide,← Nat.add_assoc,focus_right,ih]

theorem jump_left (x : Strip) (i n : ℕ) :
    slide ((focus x i).move ((focus x i).right 0) false) false n =
      focus x (i+(n+1)) := by
  rw [focus_left,slide_left,show i+1+n = i+(n+1) by omega]

theorem jump_right (x : Strip) (i n : ℕ) :
    slide ((focus x (i+n+1)).move ((focus x (i+n+1)).right 0) true) true n =
      focus x i := by
  rw [focus_right,slide_right]

theorem jump_right_write (x : Strip) (i n : ℕ) (b : Bool) :
    slide ((focus x (i+n+1)).move b true) true n =
      focus (put x (i+n) b) i := by
  rw [focus_right_write,slide_right]

end VASS.SingleTape
