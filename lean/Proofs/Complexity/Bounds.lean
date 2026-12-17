import Proofs.Growth
import Mathlib.Order.Monotone.Basic

/-! Growth estimates shared by the tape simulation, the printer and
the upper-bound calculations. All constants are uniform in input size. -/

namespace VASS

open Function

theorem iterate_nat_le {f : ℕ → ℕ} (h : ∀ x, x ≤ f x) {i j : ℕ} (e : i ≤ j) (x : ℕ) :
    f^[i] x ≤ f^[j] x := by
  induction e with
  | refl => exact le_rfl
  | step _ ih => rw [iterate_succ_apply'];exact ih.trans (h _)

theorem iterate_nat_mono {f : ℕ → ℕ} (h : Monotone f) (i : ℕ) : Monotone f^[i] := by
  induction i with
  | zero => exact monotone_id
  | succ i ih =>
    intro x y he
    rw [iterate_succ_apply',iterate_succ_apply']
    exact h (ih he)

theorem le_F (k x : ℕ) : x ≤ F k x := (Nat.le_succ _).trans (F_ge _ _)

theorem F_mono (k : ℕ) : Monotone (F k) := by
  induction k with
  | zero => exact fun _ _ e => Nat.succ_le_succ e
  | succ k ih =>
    intro x y h
    exact (iterate_nat_mono ih (x+1) h).trans (iterate_nat_le (le_F _) (Nat.succ_le_succ h) y)

theorem F_index {j k : ℕ} (h : j ≤ k) (x : ℕ) : F j x ≤ F k x := by
  induction h with
  | refl => exact le_rfl
  | @step i _ ih => exact ih.trans (iterate_nat_le (le_F i) (Nat.succ_le_succ (Nat.zero_le x)) x)

theorem F_step (k x : ℕ) : F k (F (k+1) x) ≤ F (k+1) (x+1) := by
  rw [F]
  exact (F_mono k) (iterate_nat_mono (F_mono k) (x+1) (Nat.le_succ _)) |>.trans
    (iterate_succ_apply' (F k) (x+1) (x+1)).ge

theorem F_two_pow (x : ℕ) : 2^x ≤ F 2 x := by
  have he := Nat.le_mul_of_pos_left (2^(x+1)) (Nat.succ_pos x)
  rw [← F_two,pow_succ] at he
  omega

theorem F_two_square (x : ℕ) : (x+1)*(x+1) ≤ F 2 x := by
  have h := Nat.mul_le_mul_left (x+1) (pow_two_ge (x+1))
  rw [← F_two, Nat.mul_add (x+1) (x+1) 1,Nat.mul_one] at h
  omega

theorem F_two_add {x y b : ℕ} (h : x ≤ b) (g : y ≤ b) : x+y ≤ F 2 b := by
  have he := F_two_square b
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at he
  omega

theorem F_two_mul {x y b : ℕ} (h : x ≤ b) (g : y ≤ b) : x*y ≤ F 2 b :=
  (Nat.mul_le_mul (Nat.le_succ_of_le h) (Nat.le_succ_of_le g)).trans (F_two_square _)

theorem F_two_exp {x y b : ℕ} (h : x ≤ b) (g : y ≤ b) : x^y ≤ F 2 (F 2 b) := by
  calc
    _ ≤ (2^b)^y := Nat.pow_le_pow_left (h.trans ((Nat.le_succ _).trans (pow_two_ge _))) _
    _ = 2^(b*y) := (pow_mul ..).symm
    _ ≤ 2^(F 2 b) := Nat.pow_le_pow_right (by decide) (F_two_mul le_rfl g)
    _ ≤ _ := F_two_pow _

theorem pad_step (k c n : ℕ) : F (k-1) (pad k c n) ≤ pad k (c+1) n := by
  rw [pad,pad,iterate_succ_apply']
  exact F_mono _ (iterate_nat_mono (F_mono _) _ (by omega))

theorem pad_inc (k c n : ℕ) : pad k c n + 1 ≤ pad k (c+1) n :=
  (F_ge _ _).trans (pad_step _ _ _)

def timeBound (k c n : ℕ) := F k (pad k c n)

theorem time_step {k : ℕ} (hk : 3 ≤ k) (c n : ℕ) :
    F 2 (timeBound k c n) ≤ timeBound k (c+1) n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact (F_index (by omega : 2 ≤ j) _).trans ((F_step j _).trans (F_mono _ (pad_inc _ _ _)))

namespace Bounds

variable {X : Type}

/-- An increasing family of majorants with one index for overhead. -/
structure Family (X : Type) where
  bound : ℕ → X → ℕ
  grow : ∀ c x, F 2 (bound c x) ≤ bound (c+1) x

def prev {k : ℕ} (hk : 3 ≤ k) : Family ℕ :=
  ⟨pad k,fun c n => (F_index (by omega : 2 ≤ k-1) _).trans (pad_step _ _ _)⟩

def time {k : ℕ} (hk : 3 ≤ k) : Family ℕ := ⟨timeBound k,time_step hk⟩

variable (B : Family X)

theorem Family.mono {i j : ℕ} (h : i ≤ j) (x : X) : B.bound i x ≤ B.bound j x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((le_F _ _).trans (B.grow _ _))

theorem Family.ge (i : ℕ) (x : X) : i ≤ B.bound i x := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact (Nat.succ_le_succ ih).trans ((F_ge _ _).trans (B.grow _ _))

def Within (f : X → ℕ) := ∃ i, ∀ x, f x ≤ B.bound i x

namespace Within

variable {B} {a b : X → ℕ}

theorem const (n : ℕ) : Within B (fun _ => n) := ⟨n,B.ge _⟩

theorem lower (h : Within B a) (g : ∀ x, b x ≤ a x) : Within B b := by
  obtain ⟨m,e⟩ := h
  exact ⟨_,fun x => (g x).trans (e x)⟩

theorem pair (h : Within B a) (g : Within B b) :
    ∃ i, ∀ x, a x ≤ B.bound i x ∧ b x ≤ B.bound i x := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨max m n,fun x => ⟨(hm _).trans (B.mono (le_max_left _ _) _),
    (hn _).trans (B.mono (le_max_right _ _) _)⟩⟩

theorem add (h : Within B a) (g : Within B b) : Within B (fun x => a x + b x) := by
  obtain ⟨i,e⟩ := h.pair g
  exact ⟨i+1,fun x => (F_two_add (e x).1 (e x).2).trans (B.grow _ _)⟩

theorem mul (h : Within B a) (g : Within B b) : Within B (fun x => a x * b x) := by
  obtain ⟨i,e⟩ := h.pair g
  exact ⟨i+1,fun x => (F_two_mul (e x).1 (e x).2).trans (B.grow _ _)⟩

theorem pow (h : Within B a) (g : Within B b) : Within B (fun x => a x ^ b x) := by
  obtain ⟨i,e⟩ := h.pair g
  exact ⟨i+2,fun x => (F_two_exp (e x).1 (e x).2).trans
    ((F_mono _ (B.grow _ _)).trans (B.grow _ _))⟩

end Within
end Bounds
end VASS
