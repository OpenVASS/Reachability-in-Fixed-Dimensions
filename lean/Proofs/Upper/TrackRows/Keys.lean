import Statements.TrackRows
import Proofs.Upper.TrackCost.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {y : Layout.Key s O → ℝ}

namespace Layout

noncomputable def unpack (G : Layout O) (s : Span) (y : Key s O → ℝ) (t : ℕ) (i : O) :=
  y (G.key s t i)

theorem fixed_unpack (G : Layout O) (s : Span) (y : Key s O → ℝ) (U : Finset O) :
    G.fixed s U (G.unpack s y) := fun i _ _ ht he =>
  congrArg y ((key_eq (link_left ht) (link_right ht)).mpr (label_edge.mpr he) :
    G.key s _ i = _)

theorem fixed.pack (h : G.fixed s U q) :
    ∃ y : Key s O → ℝ, ∀ t ∈ s.times, ∀ i ∈ U, G.unpack s y t i = q t i := by
  have H (j : Key s O) : ∃ x : ℝ, ∀ t ∈ s.times, ∀ i ∈ U, G.key s t i = j → x = q t i := by
    by_cases he : ∃ t ∈ s.times, ∃ i ∈ U, G.key s t i = j
    · obtain ⟨a,ha,k,hk,rfl⟩ := he
      refine ⟨q a k,fun t ht i _ he => ?_⟩
      have hi : i = k := congrArg Prod.fst he
      subst i
      exact h.eq hk ha ht ((key_eq ha ht).mp he.symm)
    · exact ⟨0,fun t ht i hi hj => False.elim (he ⟨t,ht,i,hi,hj⟩)⟩
  choose y hy using H
  exact ⟨y,fun t ht i hi => hy _ t ht i hi rfl⟩

noncomputable def put (G : Layout O) (s : Span) (t : ℕ) (T : O → I → ℤ)
    (j : Key s O) := if j.2 = (G.key s t j.1).2 then T j.1 else 0

theorem put_supported [DecidableEq O] {T : O → I → ℤ} (h : Supported T U)
    (G : Layout O) (s : Span) (t : ℕ) :
    Supported (G.put s t T) (G.path s U t) := by
  constructor
  · intro j i
    unfold put
    split
    · exact h.fits _ _
    · simp
  · rintro ⟨i,j⟩ hj
    by_cases hi : i ∈ U
    · have he : j ≠ (G.key s t i).2 := fun e => hj (e.symm ▸ key_mem hi G s t)
      simp [put,he]
    simp [put,h.outside _ hi]

variable [Fintype I] [Fintype O]

theorem eval_put (G : Layout O) (s : Span) (t : ℕ) (T : O → I → ℤ)
    (v : I → ℤ) (y : Key s O → ℝ) :
    evaluate (applyInt (G.put s t T) v) y = evaluate (applyInt T v) (G.unpack s y t) := by
  rw [evaluate,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (G.key s t i).2]
  · simp [applyInt,put,unpack]
    exact Or.inl rfl
  · intro j _ he
    simp [applyInt,put,he,dot]
  · simp

theorem agree_put {t' : Term d I J} {F' : Frame I} {T : O → I → ℤ} :
    Agree t' F' (G.put s t T) y ↔ Agree t' F' T (G.unpack s y t) := by
  simp only [Agree,eval_put]

end Layout

theorem Agree.supported [Fintype I] [Fintype O]
    {t' : Term d I J} {F' : Frame I} {T : O → I → ℤ} {p q : O → ℝ}
    (h : Agree t' F' T p) (ho : ∀ i ∉ U, T i = 0)
    (hp : ∀ i ∈ U, p i = q i) : Agree t' F' T q := by
  intro j
  rw [h j]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · rw [hp i hi]
  · simp [applyInt,dot,ho i hi]

end VASS.Ordinary.Travel.Pricing
