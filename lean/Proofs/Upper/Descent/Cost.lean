import Proofs.Upper.Accounting.Rounds

/-! The potential reads the lower levels first. One occurrence
at a higher level pays even if every smaller count is reset to the
new size after an elementary enlargement. -/

namespace VASS.Budget.Profile

open Function Ordinary

variable {x y k a i j c n : ℕ} {f g : ℕ → ℕ}

def copies (c : ℕ) := (c+2)+(c+2)+1

def value (c : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => elementary c x
  | k+1 => (F (k+2))^[copies c * f (k+1)] (value c f x k)

theorem before (c x k : ℕ) (f : ℕ → ℕ) : elementary c x ≤ value c f x k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (grow _ _ _)

theorem initial (c x k : ℕ) (f : ℕ → ℕ) : x ≤ value c f x k :=
  ((Nat.le_add_right ..).trans (elementary_ge c x)).trans (before c x k f)

theorem two_calls (hk : 2 ≤ k) (hc : copies c ≤ x) :
    (F k)^[copies c * x + (c+2)] x ≤ (F (k+1))^[2] x := by
  have ha : copies c * x + (c+2) ≤ F (k+1) x + 1 := by
    have he : copies c * x + (c+2) ≤ (x+1)*(x+1) := by
      have hb := Nat.mul_le_mul (Nat.le_succ_of_le hc) (le_refl (x+1))
      rw [Nat.mul_succ (copies c)] at hb
      exact (Nat.add_le_add_left (show c+2 ≤ copies c by unfold copies;omega) _).trans hb
    exact he.trans (((F_two_square x).trans (F_index (by omega : 2 ≤ k+1) _)).trans
      (Nat.le_succ _))
  apply le_trans (iter_both (le_refl k) ha (le_F (k+1) x))
  change (F k)^[F (k+1) x + 1] (F (k+1) x) ≤ F (k+1) (F (k+1) x)
  exact le_rfl

theorem short (hc : copies c ≤ x) (hf : ∀ i, f i ≤ x) (k : ℕ) :
    value c f x k ≤ (F (k+2))^[c+2] x := by
  induction k with
  | zero =>
    exact plain_paid (by decide) (show c ≤ x by unfold copies at hc;omega)
      (le_refl (elementary c x)) le_rfl le_rfl
  | succ r ih =>
    rw [value]
    have hs := iter_both (le_refl (r+2)) (Nat.mul_le_mul_left (copies c) (hf (r+1))) ih
    rw [← iterate_add_apply] at hs
    exact hs.trans ((two_calls (by omega) hc).trans
      (iterate_nat_le (le_F (r+2+1)) (by omega : 2 ≤ c+2) x))

theorem packed (hc : copies c ≤ x) (hf : ∀ i, f i ≤ x) (k : ℕ) :
    value c f x (k+1) ≤ (F (k+2))^[copies c*x+(c+2)] x := by
  rw [value,iterate_add_apply]
  exact iter_both le_rfl (Nat.mul_le_mul_left _ (hf _)) (short hc hf k)

end VASS.Budget.Profile
