import Proofs.Upper.Descent.Cost

namespace VASS.Budget.Profile

open Function Ordinary

variable {x y k a i j c n : ℕ} {f g : ℕ → ℕ}

theorem strictly (k : ℕ) : StrictMono (F k) := by
  apply strictMono_nat_of_lt_succ
  intro v
  cases k with
  | zero => exact Nat.lt_succ_self _
  | succ j => exact (F_ge _ _).trans (F_step j v)

theorem iter_strict (k n : ℕ) : StrictMono (F k)^[n] := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro u v h
    rw [iterate_succ_apply',iterate_succ_apply']
    exact strictly k (ih h)

theorem consume (hc : copies c ≤ x) (hg : ∀ j, g j ≤ elementary c x) (k : ℕ) :
    value c g (elementary c x) k < (F (k+2))^[copies c] x := by
  have hx : x ≤ elementary c x := (Nat.le_add_right ..).trans (elementary_ge c x)
  have h₁ := short (hc.trans hx) hg k
  have h₂ : elementary c x ≤ (F (k+2))^[c+2] x :=
    plain_paid (by omega) (show c ≤ x by unfold copies at hc;omega)
      le_rfl le_rfl le_rfl
  have h₃ := h₁.trans (iterate_nat_mono (F_mono _) _ h₂)
  rw [← iterate_add_apply] at h₃
  rw [copies,iterate_succ_apply']
  exact h₃.trans_lt (F_ge _ _)

theorem pay (hc : copies c ≤ x) (hg : ∀ j, g j ≤ elementary c x)
    (hi : g (k+1) < f (k+1)) :
    value c g (elementary c x) (k+1) < value c f x (k+1) := by
  have ht := (consume hc hg k).trans_le
    (iterate_nat_mono (F_mono _) _ (initial c x k f))
  have he := iter_strict (k+2) (copies c * g (k+1)) ht
  rw [← iterate_add_apply,← Nat.mul_succ] at he
  exact he.trans_le (iterate_nat_le (le_F _) (Nat.mul_le_mul_left _ hi) _)

theorem decrease (hc : copies c ≤ x) (hg : ∀ j, g j ≤ elementary c x)
    (hi : 0 < i) (he : g i < f i) (hs : ∀ j, i < j → g j = f j)
    (hk : i ≤ k) : value c g (elementary c x) k < value c f x k := by
  induction hk with
  | refl =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact pay hc hg he
  | @step k hk ih =>
    rw [value,value,hs _ (Nat.lt_succ_of_le hk)]
    exact iter_strict _ _ ih

def top (c x : ℕ) := elementary c x + copies c*x + (c+2) + x

theorem upper (hc : copies c ≤ x) (hf : ∀ i, f i ≤ x) (k : ℕ) :
    value c f x k ≤ F (k+2) (top c x) := by
  cases k with
  | zero =>
    exact le_trans (show elementary c x ≤ top c x by unfold top;omega) (le_F ..)
  | succ k =>
    have hm : copies c*x+(c+2) ≤ top c x + 1 := by unfold top;omega
    have hx : x ≤ top c x := Nat.le_add_left ..
    apply le_trans (packed hc hf k)
    exact iter_both (le_refl (k+2)) hm hx

end VASS.Budget.Profile
