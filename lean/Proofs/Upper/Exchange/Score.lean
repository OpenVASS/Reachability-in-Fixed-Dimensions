import Statements.BinaryPath
import Mathlib.Combinatorics.Pigeonhole

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n m k p q a b t L M N : ℕ} {d g : ℕ → ℤ} {h u v : Trace}
    {x y : Bool} {f : ℕ → ℕ}

@[simp] theorem score_zero (g : ℕ → ℤ) (f : ℕ → ℕ) : score g f 0 = 0 := by simp [score]

theorem score_next (g : ℕ → ℤ) (f : ℕ → ℕ) (j : ℕ) :
    score g f (j+1) = score g f j + (f j : ℤ)*g j := sum_range_succ ..

theorem jump_le (h : Trace) (k : ℕ) : jump h k ≤ 1 := by
  unfold jump;split <;> decide

theorem step (hh : Follows n d h) (hk : k < n) :
    value h (k+1) = value h k + (jump h k : ℤ)*d k := by
  by_cases he : h (k+1) = h k
  · simp [value,jump,he]
  · simpa [jump,he] using hh k hk he

theorem sum_step (hh : Follows n d h) (hk : k ≤ n) :
    value h k = value h 0 + score d (jump h) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [step hh hk,ih (by omega),score_next,add_assoc]

theorem score_abs (hg : ∀ j < n, (g j).natAbs ≤ L) (h : Trace) (hk : k ≤ n) :
    (score g (jump h) k).natAbs ≤ n*L := by
  have h₁ : (score g (jump h) k).natAbs ≤ k*L := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [score_next,Nat.succ_mul]
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add (ih (by omega))
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact (Nat.mul_le_mul (jump_le h k) (hg k hk)).trans (by simp)
  exact h₁.trans (Nat.mul_le_mul_right _ hk)

def Top (n : ℕ) (d g : ℕ → ℤ) (x y : Bool) (h : Trace) :=
  ∀ v, Follows n d v → v 0 = x → v n = y →
    Follows n d h ∧ h 0 = x ∧ h n = y ∧ score g (jump v) n ≤ score g (jump h) n

theorem best (x y : Bool) (d : ℕ → ℤ) (hg : ∀ j < n, (g j).natAbs ≤ L) :
    ∃ h, Top n d g x y h := by
  classical
  let S := fun v => Follows n d v ∧ v 0 = x ∧ v n = y
  by_cases hs : ∃ v, S v
  · let A := fun h => (((n*L : ℕ) : ℤ) - score g (jump h) n).toNat
    have h₁ : ∃ r : ℕ, ∃ h, S h ∧ A h = r := by
      obtain ⟨v,hv⟩ := hs
      exact ⟨_,v,hv,rfl⟩
    obtain ⟨h,⟨hh,hx,hy⟩,he⟩ := Nat.find_spec h₁
    refine ⟨h,fun v hv h₀ hn => ⟨hh,hx,hy,?_⟩⟩
    have h₂ : A h ≤ A v := he.trans_le (Nat.find_min' h₁ ⟨v,⟨hv,h₀,hn⟩,rfl⟩)
    have := score_abs hg v le_rfl
    unfold A at h₂
    omega
  · exact ⟨fun _ => false,fun v hv h₀ hn => False.elim (hs ⟨v,hv,h₀,hn⟩)⟩

end VASS.Ordinary.Raw.Reward.Layers
