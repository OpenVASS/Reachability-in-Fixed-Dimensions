import Proofs.Upper.Dyadic.Half

namespace VASS.Ordinary.Raw.Dyadic

variable {k F m n P a b c D N x y i j r s E U : ℕ}

def point (P m j : ℕ) :=
  if j ≤ (m+1)*P then left P j else period P m - left P (count P m - j)

theorem lpoint (h : j ≤ (m+1)*P) : point P m j = left P j := if_pos h

theorem rpoint (h : (m+1)*P ≤ j) :
    point P m j = period P m - left P (count P m - j) := by
  rcases h.eq_or_lt with rfl|h'
  · rw [lpoint le_rfl,count,two_mul,Nat.add_sub_cancel,finish,period,two_mul,Nat.add_sub_cancel]
  exact if_neg h'.not_ge

theorem first : point P m 0 = 0 := lpoint (Nat.zero_le _)

theorem last : point P m (count P m) = period P m := by
  rw [rpoint (by unfold count;omega),Nat.sub_self,left,Nat.sub_zero]

theorem bottom (hj : j ≤ (m+1)*P) : left P j ≤ P*2^m :=
  (left_mono _ hj).trans_eq (finish ..)

theorem advance (hj : j < count P m) :
    point P m j ≤ point P m (j+1) ∧ point P m (j+1) ≤ period P m ∧
    P*(point P m (j+1) - point P m j) ≤ P + min (point P m j) (period P m - point P m j) := by
  unfold count at hj
  rcases lt_or_ge j ((m+1)*P) with h|h
  · rw [lpoint h.le,lpoint h]
    have hx := bottom h.le
    have hy := bottom (show j+1 ≤ (m+1)*P from h)
    rw [left] at hy ⊢
    rw [Nat.add_sub_cancel_left]
    have := width_le (P := P) (j := j)
    unfold period
    omega
  rw [rpoint h,rpoint (h.trans (Nat.le_succ _))]
  let i := count P m - (j+1)
  have he : count P m - j = i+1 := by unfold i count;omega
  have hx := bottom (show i+1 ≤ (m+1)*P by unfold i count;omega)
  have hy := width_le (P := P) (j := i)
  rw [he]
  change period P m - left P (i+1) ≤ period P m - left P i ∧ _
  rw [left] at hx ⊢
  have hz : period P m - left P i - (period P m - (left P i + width P i)) =
      width P i := by unfold period;omega
  change period P m - (left P i + width P i) ≤ period P m - left P i ∧
    period P m - left P i ≤ period P m ∧
    P*(period P m - left P i - (period P m - (left P i + width P i))) ≤ _
  rw [hz]
  unfold period
  omega

end VASS.Ordinary.Raw.Dyadic
