import Statements.JointPrices
import Proofs.Upper.GeneralStart.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {l n₀ j₀ : ℕ}

namespace Joint

/-- H below N occupies the first slot of the block for N.
The slots for A on N sites then increase with path rank and depth. -/
def index (p N k l : ℕ) := N*block p + (k*(p+1)+l+1)

theorem first (p N k l : ℕ) : N*block p < index p N k l :=
  Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem last (hn : N ≤ n₀) (hk : k₀ ≤ p) (hl : l ≤ p) :
    index p N k₀ l < (n₀+1)*block p := by
  have h := Loss.lex (Nat.lt_succ_of_le hk) hl
  rw [Nat.add_mul,one_mul]
  apply Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hn)
  rw [block,pow_two]
  exact Nat.succ_lt_succ h

theorem rank_before (hk : j < k₀) (hl : l ≤ p) :
    index p N j l < index p N k₀ n₀ := by
  exact Nat.add_lt_add_left (Nat.succ_lt_succ
    ((Loss.lex hk hl).trans_le (Nat.le_add_right ..))) _

theorem depth_before (hl : l < j) : index p N k₀ l < index p N k₀ j :=
  Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.add_lt_add_left hl _)) _

theorem growth_le (p : ℕ) : 24 ≤ growth p := by unfold growth; omega

theorem coeff_ge (hm : 1 ≤ m) (p n : ℕ) : m ≤ coeff m p n := by
  have h : 1 ≤ growth p := (by decide : 1 ≤ 24).trans (growth_le p)
  simpa [coeff] using pow_le_pow_right₀ hm (one_le_pow₀ (n:=n) h)

theorem coeff_succ (m : ℝ) (p n : ℕ) : coeff m p (n+1) = (coeff m p n)^(growth p) := by
  rw [coeff,coeff,pow_succ,pow_mul]

theorem next_coeff (hm : 1 ≤ m) (p n : ℕ) : coeff m p n^24 ≤ coeff m p (n+1) := by
  rw [coeff_succ]
  exact pow_le_pow_right₀ (hm.trans (coeff_ge hm _ _)) (growth_le _)

theorem step (m : ℝ) (p n : ℕ) :
    coeff m p (n+1) =
      (coeff m p n^100*(coeff m p n^128)^(Loss.exponent (Loss.steps p)))^200 := by
  rw [coeff_succ,growth,pow_mul,pow_add,pow_mul]

end Joint

end VASS.Ordinary.Travel.Pricing
