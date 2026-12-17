import Proofs.Upper.JointPrices.Index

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

structure Claim (d : ℕ) (I J K O : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype O]
    [DecidableEq O] (m : ℝ) (n : ℕ) : Prop where
  rooted : ∀ {A : Data} {X : Track d I J K O} {G : Layout O} {s : Span} {U P : Finset O} {k₀ : ℕ},
    Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width+n+1) A →
    Runs X G s U A 1 → G.Nested s U → P ⊆ G.roots s U → P.Nonempty →
    X.Rank G s U k₀ → k₀ ≤ A.width → index A.width U.card k₀ (U \ P).card < n →
    Control X G s U A.precision (coeff m A.width n)
  high : ∀ {A : Data} {N : ℕ},
    Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width+n+1) A →
    N*block A.width < n → HighBelow d I J K O A m (coeff m A.width n) N

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

omit [DecidableEq O] in
theorem empty (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width+n+1) A)
    (hx : Runs X G s ∅ A 1) (hn : G.Nested s ∅) :
    Control X G s ∅ A.precision (coeff m A.width n) := by
  have h₀ := (hrd.limits le_rfl).mone
  have hf : G.fixed s ∅ (fun t => (X t).price) := by simp [Layout.fixed]
  have hl := hrd.fixed hx hn hf zero_le_one
  rw [mul_one] at hl
  have hc := coeff_ge h₀ A.width n
  refine ⟨G,hx.toFollows.backs.division (by simp [Layout.calm]),?_⟩
  rw [Layout.sum,sum_empty]
  exact mul_nonneg (hrd.pos.le.trans hc)
    (neg_le_iff_add_nonneg.mp (hl.trans (mul_le_mul_of_nonneg_right hc (hx.bill_nonneg _))))

theorem Claim.forest (ih : Claim d I J K O m n) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width+n+1) A)
    (hx : Runs X G s U A 1) (hn : G.Nested s U) (hk : X.Rank G s U k₀) (hc : k₀ ≤ A.width)
    (hi : ∀ P : Finset O, index A.width U.card k₀ (U \ P).card < n) :
    Control X G s U A.precision (coeff m A.width n) := by
  rcases eq_empty_or_nonempty U with he|hu
  · subst U
    exact empty hrd hx hn
  refine Control.forest (fun r hr => ?_)
  obtain ⟨hg,hs,_⟩ := mem_parts.mp hr
  exact ih.rooted hrd (hx.sub hs hg) (hn.sub hs Subset.rfl) Subset.rfl
    (hn.piece_roots r hr hu) (hk.sub hs) hc (hi _)

theorem Claim.through (ih : Claim d I J K O m n) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (Loss.steps A.width+n+1) A)
    (hi : (N+1)*block A.width ≤ n) : Through d I J K O A (coeff m A.width n) N := by
  intro X G s U hu hx hn
  exact ih.forest hrd hx hn hx.rank le_rfl fun P =>
    (last hu le_rfl ((card_le_card (sdiff_subset (s:=U) (t:=P))).trans hx.card.le)).trans_le hi

end Joint

end VASS.Ordinary.Travel.Pricing
