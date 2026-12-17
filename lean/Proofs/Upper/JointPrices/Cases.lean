import Proofs.Upper.JointPrices.Forest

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

theorem Claim.rank (ih : Claim d I J K O m n)
    (hc : k₀ ≤ A.width) (hi : index A.width N k₀ l ≤ n) :
    LowerRank d I J K O A m (coeff m A.width n) N k₀ (Loss.steps A.width+n+1) := by
  intro X G s U S hrd he hx hn hk
  have hk₀ := Nat.zero_lt_of_lt (hk _ hx.good.lo_mem)
  have hr : X.Rank G s U (k₀-1) := fun t ht => Nat.le_sub_one_of_lt (hk t ht)
  refine ih.forest (A:=A.next S) hrd hx hn hr ((Nat.sub_le _ _).trans hc) fun P => ?_
  rw [he]
  exact (rank_before (Nat.sub_lt hk₀ Nat.zero_lt_one)
    ((card_le_card (sdiff_subset (s:=U) (t:=P))).trans hx.card.le)).trans_le hi

theorem Claim.depth (ih : Claim d I J K O m n) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width+n+1) A)
    (hc : k₀ ≤ A.width) (hi : index A.width N k₀ l ≤ n) :
    LowerDepth d I J K O A (coeff m A.width n) N k₀ l := by
  intro X G s U P he hx hn hp hne hk hl
  refine ih.rooted hrd hx hn hp hne hk hc ?_
  rw [he]
  exact (depth_before hl).trans_le hi

theorem Claim.up (ih : Claim d I J K O m n) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width+n+1) A)
    (hi : N*block A.width ≤ n) : HighBelow d I J K O A m (coeff m A.width (n+1)) N := by
  cases N with
  | zero =>
    intro X G s U P hu
    exact False.elim (Nat.not_lt_zero _ hu)
  | succ N =>
    have hm := (hrd.limits le_rfl).mone
    have h := hrd.limits (coeff_ge hm A.width n)
    have hl : LossThrough d I J K O A (coeff m A.width n) N := Through.loss (ih.through hrd hi) h.pos
    have hh : HighBelow d I J K O A m (coeff m A.width n) N := ih.high (N:=N) hrd (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self N) (by unfold block; omega)) hi)
    have hu : HighBelow d I J K O A m (coeff m A.width n ^ 24) (N+1) := high_root A m _ N h hl hh
    intro X G s U P he hx hn hp ha
    exact (hu he hx hn hp ha).trans (mul_le_mul_of_nonneg_right (next_coeff hm _ _)
      (hx.initial_nonneg _ _))

theorem Claim.arbitrary (ih : Claim d I J K O m n)
    (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width+(n+1)+1) A)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (hne : P.Nonempty) (hk : X.Rank G s U k₀)
    (hc : k₀ ≤ A.width) (hi : index A.width U.card k₀ (U \ P).card ≤ n) :
    Control X G s U A.precision (coeff m A.width (n+1)) := by
  have hr := hrd.take (Nat.le_succ (Loss.steps A.width+n+1))
  have hu := card_pos.mpr (hne.mono (hp.trans (G.roots_sub s U)))
  have hi' := lt_of_lt_of_le (first ..) hi
  have hf : Through d I J K O A (coeff m A.width n) (U.card-1) :=
    ih.through hr (by rw [Nat.sub_add_cancel hu]; exact hi'.le)
  have hm := (hrd.limits le_rfl).mone
  have h := hrd.limits (coeff_ge hm A.width n)
  rw [step]
  exact Margin.general ⟨h,le_rfl,rfl⟩ hrd (by omega) hf (ih.high hr hi')
    (ih.rank hc hi) (ih.depth hr hc hi) hx hn hp hne hk

end Joint

end VASS.Ordinary.Travel.Pricing
