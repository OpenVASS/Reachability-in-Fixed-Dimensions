import Proofs.Upper.SingleTape.Access

/-! Two traversals of the selected column. The outward traversal
stops on its first zero. The return traversal stops on the guard. -/

namespace VASS.SingleTape

open Function Printer

variable {r i n : ℕ} {v : Reg} {x : Strip} {m : Move}

theorem seek_zero (h : Columns r v x) (hi : i ≤ r) (m : Move)
    (hn : 0 < n) (hv : n ≤ v i) :
    Route (access r i m) (n*(r+1)) (.inl .first) (slot x r i 1)
      (.inl .seek) (slot x r i (n+1)) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [Nat.one_mul]
    apply forward_access
    rw [slot_read,h.read i hi,decide_eq_true (by omega : 0 < v i)]
    rfl
  | succ n hn ih =>
    rw [Nat.succ_mul]
    refine (ih (by omega)).seq ?_
    apply forward_access
    rw [slot_read,h.read i hi,decide_eq_true (by omega : n < v i)]
    rfl

theorem back_home (h : Columns r v x) (hi : i ≤ r) (m : Move) (hn : n ≤ v i) :
    Route (access r i m) (n*(r+1)+(i+1)) (.inl .back) (slot x r i n)
      (.inr false) x := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add,slot_zero]
    have e := jump_right x 0 i
    rw [Nat.zero_add,focus_zero] at e
    have g : Route (access r i m) (i+1) (.inl .back) (focus x (i+1)) (.inr false)
        (slide ((focus x (i+1)).move ((focus x (i+1)).right 0) true) true i) :=
      .one (by rw [focus_read,h.guard i hi]; rfl)
    rwa [e] at g
  | succ n ih =>
    have ha : x.left (addr r i n) = true := by
      rw [h.read i hi,decide_eq_true (by omega : n < v i)]
    have g := return_same (s := .back) (t := .inl .back) (m := m) ha rfl
    exact (g.seq (ih (by omega))).more (by rw [Nat.succ_mul]; omega)

theorem column_zero (h : Columns r v x) (hi : i ≤ r) (m : Move) (hz : v i = 0) :
    ∃ y, Route (access r i m) (addr r i 0 + 1) (.inl .first) (slot x r i 1)
      (.inr true) y ∧ Columns r (update v i (adjust (v i) m)) y ∧ y.right = x.right := by
  have hzero : x.left (addr r i 0) = false := by simp [h.read i hi,hz]
  have go (b : Bool) (e : (access r i m).transition .first false =
        (.inr true,b,true,addr r i 0)) :
      Route (access r i m) (addr r i 0 + 1) (.inl .first) (slot x r i 1)
        (.inr true) (put x (addr r i 0) b) := by
    have a := jump_right_write x 0 (addr r i 0) b
    rw [Nat.zero_add,focus_zero] at a
    change Route _ _ _ (focus x (addr r i 0+1)) _ _
    rw [← a]
    exact .one (by rw [focus_read,hzero,e])
  cases m with
  | right =>
    refine ⟨_,go true rfl,?_,rfl⟩
    simpa only [hz,adjust] using h.inc hi
  | stay | left =>
    refine ⟨_,go false rfl,?_,rfl⟩
    have eh : put x (addr r i 0) false = x := by
      rw [← hzero]
      simp [put]
    rw [eh]
    convert h using 1
    funext k
    by_cases he : k = i
    · subst k
      simp [adjust,hz]
    exact update_of_ne he _ _

end VASS.SingleTape
