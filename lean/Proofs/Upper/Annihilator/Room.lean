import Statements.Panel
import Proofs.Upper.Annihilator.Theorem
import Proofs.Upper.ScanTickets.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Finset

noncomputable section

variable {d l r D L B M S P R W Q T c p q : ℕ} {G : List (Arc d)} {J U : Finset (Fin d)}
  {A : Spine d l r} {x y u v : Stocking d} {f : ℕ → Row d} {E F : End d}

namespace Panel

variable {I : Panel d l r} {Z : Fin d → Row d}

theorem room_le : scanSize (ticketSize M) ≤ room M := Nat.le_mul_of_pos_left _ (by decide)

theorem reserve : 8*(M+1)^2 ≤ room M := by
  unfold room scanSize ticketSize
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_succ _)
    (Nat.le_self_pow (by decide : 3 ≠ 0) _))

theorem in_room : ticketSize M ≤ room M :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans reserve

theorem input_le : M ≤ room M := (Slice.within M).trans in_room

theorem ample : 3*M+1 ≤ room M := (show 3*M+1 ≤ 8*(M+1)^2 by nlinarith).trans reserve

theorem budget (h : room M ≤ P) (hs : Scale P R W S Q T) : 2^M ≤ S :=
  (Nat.pow_le_pow_right (by decide) (input_le.trans h)).trans hs.data

theorem floors : (2^M + 2^M : ℕ) ≤ floor M := by
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (show M+1 ≤ 2*M+1 by omega)

theorem fixed (hB : B ≤ 2^M) (hL : L ≤ 2^M) : (B+B)*L ≤ floor M := by
  apply (Nat.mul_le_mul (Nat.add_le_add hB hB) hL).trans
  rw [← mul_two,← pow_succ,← pow_add,show M+1+M=2*M+1 by omega]
  exact le_rfl

theorem minor (hd : d ≤ M) : minorSize d (2^M) ≤ 2^((2*M+1)*M) := by
  have h₁ : d+1 ≤ 2^M := (Nat.add_le_add_right hd 1).trans Nat.lt_two_pow_self
  have h₂ : (2^M+1 : ℕ) ≤ 2^(M+1) := by
    rw [pow_succ]
    have : 0 < 2^M := Nat.pow_pos (by decide)
    omega
  have hh := Nat.mul_le_mul h₁ h₂
  rw [← pow_add,show M+(M+1)=2*M+1 by omega] at hh
  rw [minorSize,pow_mul]
  exact (Nat.pow_le_pow_left hh d).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hd)

theorem level_fits (hd : d ≤ M) : minorSize d (2^M) ≤ 2^(room M) :=
  (minor hd).trans (Nat.pow_le_pow_right (by decide)
    ((show (2*M+1)*M ≤ 8*(M+1)^2 by nlinarith).trans reserve))

theorem level_rhs (hd : d ≤ M) : Spine.levelCost d (2^M) (2^M) ≤ 2^(room M) := by
  unfold Spine.levelCost
  rw [← mul_two,← pow_succ]
  apply (Nat.mul_le_mul (hd.trans Nat.lt_two_pow_self.le)
    (Nat.mul_le_mul_right _ (minor hd))).trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ reserve
  nlinarith

theorem Allows.floor_left (h : Allows M D x u) (i : Fin d) :
    min (x i) (2^M+2^M) ≤ u i := (min_le_min le_rfl floors).trans (h.1 i)

theorem Allows.small (h : Allows M D x u) {i : Fin d} (e : x i ≤ 2^M) :
    (x i : ℤ) ≤ u i := by
  have hh := h.floor_left i
  omega

theorem Allows.access (h : Allows M D x u) (hB : B ≤ 2^M) (hL : L ≤ 2^M) (i : Fin d) :
    fixedFloor B L x i ≤ u i :=
  (min_le_min le_rfl (fixed hB hL)).trans (h.1 i)

end Panel
end
end VASS.Ordinary.Raw.Terminal
