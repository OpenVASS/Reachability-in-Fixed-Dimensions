import Proofs.Upper.SingleTape.Columns
import Mathlib.Tactic.DeriveFintype

/-! Access a single unary column. The first cell gives the zero flag.
After modifying the end of a positive column, the head follows the
remaining ones back to the separating row of zeros. -/

namespace VASS.SingleTape

open Printer

inductive Phase where
  | enter | first | seek | erase | back
  deriving Fintype

def access (r i : ℕ) (m : Move) : Jump Phase Bool where
  start := .enter
  transition s b :=
    match s with
    | .enter => (.inl .first,b,false,addr r i 0)
    | .first => if b then (.inl .seek,true,false,r)
        else (.inr true,match m with | .right => true | _ => false,true,addr r i 0)
    | .seek => if b then (.inl .seek,true,false,r) else
        match m with
        | .right => (.inl .back,true,true,r)
        | .stay => (.inl .back,false,true,r)
        | .left => (.inl .erase,false,true,r)
    | .erase => (.inl .back,false,true,r)
    | .back => if b then (.inl .back,true,true,r) else (.inr false,false,true,i)

theorem access_bound {i r : ℕ} (hi : i ≤ r) (m : Move) :
    (access r i m).Bounded (2*r+1) := by
  intro s b
  have a : addr r i 0 ≤ 2*r+1 := by rw [addr_first]; omega
  have e : i ≤ 2*r+1 := by omega
  have g : r ≤ 2*r+1 := by omega
  cases s <;> cases b <;> cases m <;> first | exact a | exact e | exact g

def slot (x : Strip) (r i j : ℕ) := focus x (i + j*(r+1) + 1)

@[simp] theorem slot_zero (x : Strip) (r i : ℕ) :
    slot x r i 0 = focus x (i+1) := by simp [slot]

@[simp] theorem slot_read (x : Strip) (r i j : ℕ) :
    (slot x r i (j+1)).right 0 = x.left (addr r i j) := focus_read _ _

variable {r i j : ℕ} {x : Strip} {m : Move} {s : Phase} {t : Phase ⊕ Bool}

theorem enter_access (r i : ℕ) (m : Move) (x : Strip) :
    Route (access r i m) (addr r i 0 + 1) (.inl .enter) x (.inl .first) (slot x r i 1) := by
  have h := jump_left x 0 (addr r i 0)
  rw [focus_zero,Nat.zero_add] at h
  change Route _ _ _ _ _ (focus x (addr r i 0 + 1))
  rw [← h]
  exact .one rfl

theorem forward_access
    (h : (access r i m).transition s ((slot x r i j).right 0) =
      (t,(slot x r i j).right 0,false,r)) :
    Route (access r i m) (r+1) (.inl s) (slot x r i j) t (slot x r i (j+1)) := by
  have eq : slide ((slot x r i j).move ((slot x r i j).right 0) false) false r =
      slot x r i (j+1) := by
    unfold slot
    rw [jump_left,Nat.succ_mul]
    congr 1
    omega
  rw [← eq]
  exact .one h

theorem return_access {b : Bool}
    (h : (access r i m).transition s ((slot x r i (j+1)).right 0) = (t,b,true,r)) :
    Route (access r i m) (r+1) (.inl s) (slot x r i (j+1)) t
      (slot (put x (addr r i j) b) r i j) := by
  have eq : slide ((slot x r i (j+1)).move b true) true r =
      slot (put x (addr r i j) b) r i j := by
    change slide ((focus x (addr r i j + 1)).move b true) true r = _
    have e : addr r i j = i+j*(r+1)+1+r := by
      unfold addr
      rw [Nat.succ_mul]
      omega
    rw [e,jump_right_write]
    rfl
  rw [← eq]
  exact .one h

theorem return_same {b : Bool}
    (e : x.left (addr r i j) = b)
    (h : (access r i m).transition s b = (t,b,true,r)) :
    Route (access r i m) (r+1) (.inl s) (slot x r i (j+1)) t (slot x r i j) := by
  have g := return_access (x := x) (j := j) (s := s) (t := t) (b := b) (m := m)
    (r := r) (i := i) (by rw [slot_read,e,h])
  rw [← e] at g
  simpa [put] using g

end VASS.SingleTape
