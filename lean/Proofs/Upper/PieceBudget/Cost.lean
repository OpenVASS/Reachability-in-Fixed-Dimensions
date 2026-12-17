import Proofs.Upper.PieceBudget.Pieces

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
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}

theorem Span.not_good {w : ℕ → ℝ} (he : ¬s.good) : s.total w = 0 := by
  have ht : s.times = ∅ := Ico_eq_empty_of_le (le_of_not_gt he)
  simp [total,ht]

theorem Span.total_three (hr : r.inside s) (hg : r.good) (w : ℕ → ℝ) :
    (Span.mk s.lo r.lo).total w + r.total w + (Span.mk r.hi s.hi).total w = s.total w := by
  have he := total_split (s:=⟨s.lo,r.hi⟩) w hr.1 hg.le
  change (Span.mk s.lo r.lo).total w + r.total w = _ at he
  rw [he]
  exact total_split w (hr.1.trans hg.le) hr.2

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Runs.basic_nonneg (hx : Runs X G s U A b) (P : Finset O) (E : ℕ) :
    0 ≤ X.basic G s U P E :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx.height_nonneg _)) (hx.without_nonneg _ _)

theorem Runs.basic_sub (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U) (hr : r.inside s)
    (hg : r.good) (E : ℕ) : X.basic G r U P E ≤ X.basic G s U P E :=
  add_le_add (mul_le_mul_of_nonneg_left (hx.toFollows.height_sub hp hr hg)
    (Nat.cast_nonneg _)) (hx.partial_bill hr sdiff_subset E)

namespace Pieces

theorem run (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j < n) : Runs X G (Λ.piece j) U A 1 :=
  h.runs.sub (h.greedy.piece hj) (Λ.valid _)

theorem roots (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j < n) : P ⊆ G.roots (Λ.piece j) U :=
  h.root.trans (Layout.roots_inside (h.greedy.piece hj))

theorem loss (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j < n) (hr : r.inside (Λ.piece j)) :
    -X.cost r ≤ B * X.basic G (Λ.piece j) U P A.precision := by
  have hb := h.margin.bpos
  have hl := h.margin.lpos
  by_cases hg : r.good
  · have he := (h.localBound j hj r hr hg).loss (by positivity)
    rw [X.reset_bill hg ((h.roots hj).trans (Layout.roots_inside hr))] at he
    exact he.trans (mul_le_mul_of_nonneg_left ((h.run hj).basic_sub (h.roots hj) hr hg _) hb.le)
  rw [Track.cost,Span.not_good hg,neg_zero]
  exact mul_nonneg hb.le ((h.run hj).basic_nonneg _ _)

theorem nonneg (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j < n) :
    0 ≤ X.costBound G (Λ.piece j) U P A.precision B := by
  unfold Track.costBound
  linarith only [h.loss hj (inside.refl _),mul_nonneg h.margin.bpos.le
    ((h.run hj).basic_nonneg P A.precision)]

theorem price (h : Pieces X G s U P A m C B L₀ φ Λ n) (hj : j < n) (hr : r.inside (Λ.piece j)) :
    max (X.cost r) 0 ≤ X.costBound G (Λ.piece j) U P A.precision B := by
  apply max_le _ (h.nonneg hj)
  by_cases hg : r.good
  · let u := Λ.piece j
    have h₁ : (Span.mk u.lo r.lo).inside u := ⟨le_rfl,hg.le.trans hr.2⟩
    have h₂ : (Span.mk r.hi u.hi).inside u := ⟨hr.1.trans hg.le,le_rfl⟩
    have he : X.cost ⟨u.lo,r.lo⟩ + X.cost r + X.cost ⟨r.hi,u.hi⟩ = X.cost u :=
      total_three hr hg _
    change X.cost r ≤ 2*B*X.basic G u U P A.precision + X.cost u
    linarith only [he,h.loss hj h₁,h.loss hj h₂]
  rw [Track.cost,Span.not_good hg]
  exact h.nonneg hj

end Pieces

end VASS.Ordinary.Travel.Pricing
