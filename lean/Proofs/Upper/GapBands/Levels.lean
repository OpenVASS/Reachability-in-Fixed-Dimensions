import Proofs.Upper.GapBands.Denominator

/-! The high thresholds bound the omitted tests from below.
The lower bands bound the retained stock and separate a
suffix peak from the accounting cost of the prefix. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}

namespace Bands

noncomputable def levels (d C W : ℕ) (U : ℝ) : Thresholds :=
  ⟨fun n => U / denom d C W n,
   fun n => 1 / (4*denom d C W n : ℝ),
   fun n j => U / lower d C W n j⟩

theorem denom_pos (d C W n : ℕ) : 0 < (denom d C W n : ℝ) :=
  Nat.cast_pos.mpr (positive ..)

theorem lower_pos (hc : 1 ≤ C) (d W n j : ℕ) : 0 < (lower d C W n j : ℝ) :=
  Nat.cast_pos.mpr (Nat.pow_pos (lower_base hc d W n))

theorem div_compare {a b k : ℕ} (h : k*b ≤ a) (ha : 0 < (a:ℝ))
    (hb : 0 < (b:ℝ)) (hu : 0 ≤ U₀) : (k:ℝ)*(U₀/a) ≤ U₀/b := by
  rw [← mul_div_assoc,div_le_div_iff₀ ha hb,mul_comm (k:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hu

theorem high_bound (hu : 0 < U₀) (hw : U₀ ≤ W*H₀) (d C n : ℕ) :
    U₀ / denom d C W n ≤ H₀ := by
  have hp := pos_of_mul_pos_right (hu.trans_le hw) (Nat.cast_nonneg _)
  rw [div_le_iff₀' (denom_pos ..)]
  apply hw.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact_mod_cast le_trans (by unfold radix;omega) (start d C W n)

theorem chosen (hc : 1 ≤ C) (hu : 0 < U₀) (hw : U₀ ≤ W*H₀)
    (hl : denom d C W (d+1) ≤ L) :
    (levels d C W U₀).Valid d C L U₀ H₀ := by
  constructor
  · exact hu
  · change U₀ ≤ (L:ℝ)*(U₀/denom d C W (d+1))
    rw [← mul_div_assoc,le_div_iff₀ (denom_pos ..),mul_comm (L:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hu.le
  · intro i j hij
    exact div_le_div_of_nonneg_left hu.le (denom_pos ..) (Nat.cast_le.mpr (mono d C W hij))
  · exact fun n => div_pos hu (denom_pos ..)
  · exact high_bound hu hw d C
  · intro n
    exact div_le_self hu.le (by exact_mod_cast positive d C W n)
  · intro n
    have ht := denom_pos d C W n
    have h₁ : (1:ℝ) ≤ denom d C W n := by exact_mod_cast positive d C W n
    dsimp only [levels]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
    exact le_of_eq (by field_simp)
  · intro n i j hj
    apply div_le_div_of_nonneg_left hu.le (lower_pos hc d W n j)
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right (lower_base hc d W n) (by omega))
  · intro n
    refine ⟨div_pos hu (lower_pos hc ..),?_⟩
    apply lt_of_lt_of_le _ (high_bound hu hw d C n)
    apply div_lt_div_of_pos_left hu (denom_pos ..)
    apply Nat.cast_lt.mpr
    exact lt_of_lt_of_le (by have := positive d C W n; nlinarith)
      (lower_le (W := W) (n := n) (C := C) (by omega : 0 ≤ d+1))
  · exact fun n => div_compare (next ..) (denom_pos ..) (lower_pos hc ..) hu.le
  · intro n j hj
    apply div_compare _ (lower_pos hc ..) (denom_pos ..) hu.le
    exact le_trans (Nat.mul_le_mul_right _ (by omega : C ≤ 4*C)) (lower_le hj)
  · intro n j hj
    dsimp only [levels]
    have ht := denom_pos d C W n
    have ht' := lower_pos hc d W n (j+1)
    have hc' : 0 < (C:ℝ) := Nat.cast_pos.mpr hc
    rw [lower_step hj]
    push_cast
    exact le_of_eq (by field_simp)

end Bands

theorem gap_bands : GapBands := by
  obtain ⟨e,he⟩ := Bands.cost
  exact ⟨e,fun d C W U H hc hu hw => ⟨_,Bands.chosen hc hu hw (he d C W)⟩⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
