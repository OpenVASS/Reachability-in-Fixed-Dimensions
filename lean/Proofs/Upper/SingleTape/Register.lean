import Proofs.Upper.SingleTape.Sweep

/-! The register operation costs two traversals of one unary
column, plus the fixed distance to the input. -/

namespace VASS.SingleTape

open Function Printer

variable {r i n : ℕ} {v : Reg} {x : Strip}

theorem finish_column (h : Columns r v x) (hi : i ≤ r) (m : Move) (he : v i = n+1) :
    ∃ y, Route (access r i m) ((n+2)*(r+1)+(i+1)) (.inl .seek) (slot x r i (n+2))
      (.inr false) y ∧ Columns r (update v i (adjust (v i) m)) y ∧ y.right = x.right := by
  have hz : x.left (addr r i (n+1)) = false := by simp [h.read i hi,he]
  cases m with
  | right =>
    have hy : Columns r (update v i (v i+1)) (put x (addr r i (n+1)) true) := by
      have a := h.inc hi
      rwa [← he]
    have g := return_access (x := x) (r := r) (i := i) (j := n+1)
      (s := .seek) (t := .inl .back) (m := .right) (b := true)
      (by rw [slot_read,hz]; rfl)
    have hb := back_home hy hi .right (n := n+1) (by rw [update_self,he]; omega)
    refine ⟨_,(g.seq hb).more ?_,hy,rfl⟩
    rw [Nat.succ_mul (n+1)]
    omega
  | stay =>
    have g := return_same (s := .seek) (t := .inl .back) (m := .stay) hz rfl
    have hb := back_home h hi .stay (n := n+1) he.ge
    refine ⟨x,(g.seq hb).more ?_,by simpa [adjust] using h,rfl⟩
    rw [Nat.succ_mul (n+1)]
    omega
  | left =>
    have hy := h.dec hi he
    have g := return_same (s := .seek) (t := .inl .erase) (m := .left) hz rfl
    have d := return_access (x := x) (r := r) (i := i) (j := n)
      (s := .erase) (t := .inl .back) (m := .left) (b := false) rfl
    have hb := back_home hy hi .left (n := n) (by rw [update_self])
    refine ⟨_,((g.seq d).seq hb).more ?_,by simpa [adjust,he] using hy,rfl⟩
    rw [Nat.succ_mul (n+1),Nat.succ_mul n]
    omega

def columnCost (r v : ℕ) := 2*(v+2)*(r+1)

theorem access_correct (h : Columns r v x) (hi : i ≤ r) (m : Move) :
    ∃ y, Travels (access r i m) (columnCost r (v i)) x (flags v i) y ∧
      Columns r (update v i (adjust (v i) m)) y ∧ y.right = x.right := by
  have g := enter_access r i m x
  cases he : v i with
  | zero =>
    obtain ⟨y,hp,hy,hr⟩ := column_zero h hi m he
    rw [he] at hy
    refine ⟨y,?_,hy,hr⟩
    simp only [Travels,flags,he,decide_true]
    exact (g.seq hp).more (by rw [addr_first]; unfold columnCost; omega)
  | succ n =>
    have hp := seek_zero h hi m (Nat.succ_pos n) he.ge
    obtain ⟨y,hf,hy,hr⟩ := finish_column h hi m he
    rw [he] at hy
    refine ⟨y,?_,hy,hr⟩
    simp only [Travels,flags,he,Nat.succ_ne_zero,decide_false]
    refine ((g.seq hp).seq hf).more ?_
    rw [addr_first]
    unfold columnCost
    rw [Nat.mul_assoc,Nat.add_mul (n+1) 2,Nat.succ_mul (n+1)]
    have hs : n.succ*(r+1) = (n+1)*(r+1) := rfl
    omega

end VASS.SingleTape
