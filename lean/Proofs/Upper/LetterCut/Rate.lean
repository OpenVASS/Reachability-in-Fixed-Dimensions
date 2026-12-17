import Statements.PolarCut
import Proofs.Upper.LetterCut.Price

/-! For a movement of a single letter, remove a direction that is
invisible on the retained tests. In either orientation the remaining
cost is bounded by the retained displacement. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}

variable {cs ds us es : List (Visit d P)} {Ω : Finset (Letter d P)}
    {n : ℕ} {U : ℝ} {δ : Stock d}

namespace Polar


def Rate (d P E : ℕ) :=
  ∀ (I : Letter d P) (R : Finset (Fin d)) (z : Stock d), I.admits z →
    ∃ v, I.admits v ∧ (∀ j ∈ R, v j = 0) ∧
      ∀ i, |z i - v i| ≤ E * mass R (variation z)

theorem rate : ∃ c, ∀ d P, Rate d P (elementary c (d+1+columnBound d P)) := by
  obtain ⟨c,hc⟩ := split_residual
  refine ⟨c,?_⟩
  intro d P I R z hz
  have ha : Assigned id Letter.generates [I] [z] := .cons hz .nil
  obtain ⟨q,r,hs⟩ := hc d 1 (columnBound d P) id Letter.generates R ∅ [I] [z]
    (Finset.empty_subset _) (letter_columns d P) le_rfl ha (by simp)
  have hr : I.admits r.sum := by
    cases hs.large with
    | cons hu ht =>
      cases ht
      simpa using hu
  refine ⟨r.sum,hr,hs.zero,?_⟩
  intro i
  have hs' := hs.together.total
  have ht := hs.cost
  rw [List.sum_singleton] at hs' ht
  apply le_trans _ ht
  rw [hs',Pi.add_apply,add_sub_cancel_right]
  exact (abs_sum q i).trans (le_travel (Finset.mem_univ i) q)

structure Calm (T R : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (B : ℝ) : Prop where
  paid : Ledger.Paid T x p
  low : ∀ u, u <+: p → mass R (x+u.sum) ≤ B

theorem Calm.first (h : Calm T R x (p++q) B) : Calm T R x p B :=
  ⟨h.paid.first,fun _ hu => h.low _ (List.prefix_append_of_prefix hu)⟩

theorem Calm.last (h : Calm T R x (p++q) B) : Calm T R (x+p.sum) q B := by
  refine ⟨h.paid.last,?_⟩
  intro u hu
  have hh := h.low _ ((List.prefix_append_right_inj p).mpr hu)
  rwa [List.sum_append,← add_assoc] at hh

theorem Calm.nonneg (h : Calm T R x p B) (hr : R ⊆ T) : 0 ≤ B :=
  (mass_nonneg (fun _ hi => h.paid.finish (hr hi))).trans
    (h.low _ (List.prefix_refl _))

theorem Calm.point (h : Calm T R x p B) (hr : R ⊆ T) (he : Rate d P E)
    (hp : I.admits p.sum) (i : Fin d) :
    ∃ v, I.admits v ∧ (∀ j ∈ R, v j = 0) ∧ |p.sum i - v i| ≤ E*(2*B) := by
  obtain ⟨v,hv,hz,hb⟩ := he I R p.sum hp
  exact ⟨v,hv,hz,(hb i).trans (mul_le_mul_of_nonneg_left
    (NoGain.suffix_mass (u := []) (v := p) hr h.paid h.low rfl) (Nat.cast_nonneg _))⟩

end Polar
end VASS.Ordinary.Raw.Terminal.Retain
