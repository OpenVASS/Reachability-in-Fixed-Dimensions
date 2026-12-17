import Proofs.Upper.HighRoot.Cut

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

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Limits.high_step (h : Limits A m C) (hl : LossThrough d I J K O A C U.card)
    (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hp : P ⊆ G.roots s U)
    (ha : X.above s P 1) :
    -X.cost s ≤ C^24 * X.initial G s U P A.precision := by
  have hi := hx.initial_nonneg P A.precision
  let S := s.times.filter fun j => (X.low P (C^20) j).Nonempty
  have hf (a) (ht : a ∈ s.times) (he : a ∉ S) (i) (hi : i ∈ P) :
      C^20 ≤ (X a).price i :=
    le_of_not_ge (fun h' => he (mem_filter.mpr ⟨ht,i,Track.mem_low.mpr ⟨hi,h'⟩⟩))
  by_cases he : S.Nonempty
  · let t := S.max' he
    obtain ⟨ht,hlast⟩ := mem_filter.mp (show t ∈ S from S.max'_mem he)
    rcases (le_last ht).eq_or_lt with he'|he'
    · rw [he'] at hlast
      refine (h.positive_loss hh hx hn hp le_rfl ha (h.room.trans
        (h.up (by decide : 1 ≤ 20))) hlast).trans (mul_le_mul_of_nonneg_right ?_ hi)
      rw [← pow_add]
      exact h.pow (by decide)
    have ht' : t ∈ s.links := mem_Ico.mpr ⟨(mem_times.mp ht).1,he'⟩
    exact h.split_high hl hh hx hn hp ha ht' hlast
      (hf _ (link_right ht') (fun h' => (Nat.not_succ_le_self t) (S.le_max' _ h')))
  exact (h.high_loss hl hh hx hn hp (hf _ hx.good.lo_mem (fun hu => he ⟨_,hu⟩))).trans
    (mul_le_mul_of_nonneg_right (h.pow (by decide)) hi)

theorem high_root : HighRoot := by
  intro d I J K O _ _ _ _ A m C N h hl hh X G s U P hu hx hn hp ha
  have hu' : U.card ≤ N := Nat.le_of_lt_succ hu
  exact h.high_step (fun hv => hl (hv.trans hu')) (fun hv => hh (hv.trans_le hu'))
    hx hn hp ha

end VASS.Ordinary.Travel.Pricing
