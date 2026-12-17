import Proofs.Upper.Unscanned.Floor
import Mathlib.Tactic.Linarith

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Finset

variable {d D p q L M B X : ℕ} {G w u v : List (Arc d)} {x y : Config d}
    {J U : Finset (Fin d)} {f : Fin d → ℕ}

/-- A common positive coefficient keeps all initially positive
readings strict. Entries starting at zero have their prescribed
first-order change. -/
theorem startup {I : Type} [Fintype I] (a g : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, 0 < a i ∨ 0 < g i → 0 < a i + r*g i := by
  let loss i := |g i| / a i
  have hn (i) : 0 ≤ loss i := div_nonneg (abs_nonneg _) (ha i)
  let t := 1+∑ i, loss i
  have ht : 0 < t := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun _ _ => hn _))
  refine ⟨t⁻¹,inv_pos.mpr ht,fun i h => ?_⟩
  rcases h with hi|hi
  · have hl : loss i < t := (single_le_sum (f := loss) (fun _ _ => hn _)
      (mem_univ i)).trans_lt (lt_add_of_pos_left _ zero_lt_one)
    have hu := (div_lt_iff₀ hi).mp hl
    have he := (neg_le_abs (g i)).trans_lt hu
    rw [inv_mul_eq_div,← neg_lt_iff_pos_add,← neg_div]
    exact (div_lt_iff₀ ht).mpr (by rwa [mul_comm])
  · exact add_pos_of_nonneg_of_pos (ha i) (mul_pos (inv_pos.mpr ht) hi)

theorem fixed_use : FixedUse := by
  intro d G J p L B D x E hd h
  constructor
  · intro hz a ha
    let g := liftRow (gainColumn D E)
    obtain ⟨r,hr,hs⟩ := startup a g ha.1
    have hg (i) (hi : i ∈ J) : 0 < (a + r • g) i := by
      apply hs
      by_cases hu : i ∈ E.small
      · right
        have hv := h.setup.grows _ hu
        have hp : 0 < (D : ℤ)*effect E.gain i :=
          mul_pos (by exact_mod_cast hd) (by omega)
        dsimp only [g,liftRow,gainColumn]
        exact_mod_cast hp
      · exact .inl (ha.2 _ (mem_sdiff.mpr ⟨hi,hu⟩))
    refine ⟨r,hr,fun i => ?_,hg⟩
    by_cases hi : i ∈ J
    · exact (hg i hi).le
    · simpa [liftRow,gainColumn,hz _ hi] using ha.1 i
  · intro S Q T n y a z hb hn hy hm hx hz
    obtain ⟨h₁,h₂⟩ := h.access y hy
    refine ⟨⟨h.setup.access,h.setup.gain,h.setup.first.trans hb,h.setup.second.trans hb,
      h.setup.live,h.setup.grows⟩,h.neutral,h₁,h₂,hm,hx,fun i => ?_,hn⟩
    rw [hz,gainColumn]
    ring

end VASS.Ordinary.Raw.Terminal
