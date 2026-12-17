import Proofs.Upper.JointPrices.Cases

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

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem induction (d : ℕ) (I J K O : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype O]
    [DecidableEq O] (m : ℝ) (n : ℕ) : Claim d I J K O m n := by
  induction n with
  | zero =>
    constructor
    · intro A X G s U P k₀ _ _ _ _ _ _ _ hi
      exact False.elim (Nat.not_lt_zero _ hi)
    · intro A N _ hi
      exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    constructor
    · intro A X G s U P k₀ hrd hx hn hp hne hk hc hi
      exact ih.arbitrary hrd hx hn hp hne hk hc (Nat.le_of_lt_succ hi)
    intro A N hrd hi
    exact ih.up (hrd.take (Nat.le_succ (Loss.steps A.width+n+1))) (Nat.le_of_lt_succ hi)

theorem limits (hrd : Rounds d L M m (rounds A.width) A) : Limits A m (bound m A.width) :=
  hrd.limits (coeff_ge (hrd.limits le_rfl).mone _ _)

end Joint

theorem joint_prices : JointPrices := by
  intro d I J K O _ _ _ _ _ A m hrd
  have h := Joint.induction d I J K O m (Joint.steps A.width)
  exact ⟨h.through hrd (Nat.le_succ _),h.high hrd (Nat.lt_succ_self _)⟩

end VASS.Ordinary.Travel.Pricing
