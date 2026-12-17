import Proofs.Upper.HighRoot.Large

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

theorem Follows.cut_stock (hx : Follows X G s U) (hp : P ⊆ G.roots s U)
    (ht : t ∈ s.links) (ha : ∀ i ∈ P, q ≤ (X (t+1)).price i) :
    ∃ W ⊆ P, (∀ i ∈ W, q ≤ (X t).price i) ∧
      stock W (X t).output = stock P (X (t+1)).input := by
  let W := P.filter fun i => q ≤ (X t).price i
  refine ⟨W,filter_subset ..,fun _ hi => (mem_filter.mp hi).2,?_⟩
  rw [← hx.stock_match hp ht]
  refine sum_subset (filter_subset ..) ?_
  intro i hi hw
  obtain ⟨hu,hg⟩ := Layout.mem_roots.mp (hp hi)
  apply (hx.joins i hu t ht (hg t ht)).jump
  exact fun he => hw (mem_filter.mpr ⟨hi,he.symm ▸ ha i hi⟩)

namespace Limits

theorem combine (h : Limits A m C) (hf : 0 ≤ f)
    (h₁ : -a₁ ≤ C^2*C^20*f) (h₂ : -a₂ ≤ C^10 * (w+f))
    (h₃ : C^20*w ≤ C^4 * (max a₁ 0 + C^20*f)) : -(a₁+a₂) ≤ C^24*f := by
  have hc := h.pos
  have h₄ : -a₂ ≤ max a₁ 0 + C^15*f := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < C^20)
    linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C^20),
      mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ C^10),
      mul_le_mul_of_nonneg_right (h.pow (by decide : 14 ≤ 20)) (le_max_right a₁ 0),
      mul_le_mul_of_nonneg_right (h.add_pow (by decide : 14 < 15) (by decide : 10 < 15))
        (show 0 ≤ C^20*f by positivity)]
  have h₅ : max a₁ 0 ≤ a₁+C^22*f := max_le (le_add_of_nonneg_right (by positivity))
    (by linarith only [h₁])
  linarith only [h₄,h₅,
    mul_le_mul_of_nonneg_right (h.add_pow (by decide : 15 < 24) (by decide : 22 < 24)) hf]

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem split_high (h : Limits A m C) (hl : LossThrough d I J K O A C U.card)
    (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hp : P ⊆ G.roots s U)
    (ha : X.above s P 1) (ht : t ∈ s.links)
    (he : (X.low P (C^20) t).Nonempty)
    (hf : ∀ i ∈ P, C^20 ≤ (X (t+1)).price i) :
    -X.cost s ≤ C^24 * X.initial G s U P A.precision := by
  obtain ⟨ht₁,ht₂⟩ := mem_links.mp ht
  let r : Span := ⟨s.lo,t+1⟩
  let u : Span := ⟨t+1,s.hi⟩
  have hr : r.inside s := ⟨le_rfl,ht₂.le⟩
  have hu : u.inside s := ⟨Nat.le_succ_of_le ht₁,le_rfl⟩
  have hs : X.cost r + X.cost u = X.cost s := total_split _ hu.1 ht₂.le
  have hx' := hx.sub hr (Nat.lt_succ_of_le ht₁)
  have hn' : G.Nested r U := hn.sub hr Subset.rfl
  have hp' := hp.trans (Layout.roots_inside hr)
  have hc := h.pos
  have hi := hx.prefix_initial hr rfl P A.precision
  have hq := h.room.trans (h.up (by decide : 1 ≤ 20))
  obtain ⟨W,hw,hw',hw''⟩ := hx.toFollows.cut_stock hp ht hf
  change X.finish r W = X.start u P at hw''
  rw [← hs]
  apply h.combine (hx.initial_nonneg _ _) (w:=X.start u P)
  · exact (h.positive_loss hh hx' hn' hp' le_rfl ha hq he).trans
      (mul_le_mul_of_nonneg_left hi (by positivity))
  · refine (h.high_loss hl hh (hx.sub hu ht₂) (hn.sub hu Subset.rfl)
      (hp.trans (Layout.roots_inside hu)) hf).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((hx.partial_bill hu sdiff_subset _).trans (hx.without_le _ _))) (by positivity)
  rw [← hw'']
  exact (h.positive_output hh hx' hn' hp' le_rfl ha hw (h.mone.trans hq) hw').trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi
      (by positivity))) (by positivity))

end Limits

end VASS.Ordinary.Travel.Pricing
