import Proofs.Upper.ScanForm.Old
import Proofs.Upper.Unscanned.Input

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

variable {B : Sheet d} {r : ℝ} {m : k.Y → ℝ} {y : B.Y → ℝ} {a : Stock d}

structure Eligible (J U : Finset (Fin d)) (a u : Stock d) : Prop where
  actual : ∀ i ∈ J, 0 ≤ u i
  nominal : ∀ i ∈ J \ U, 0 < a i
  compare : ∀ i ∈ J \ U, a i ≤ u i

variable {ε : ℝ} {u : Stock d}

theorem small (C : ℕ) (ha : Eligible J U a u) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r+r ≤ ε ∧ ∀ i ∈ J \ U, (C : ℝ)*(r+r) < a i := by
  obtain ⟨t,ht,hl⟩ := startup (fun i => max (a i) 0) (fun _ => -(C : ℝ))
    (fun _ => le_max_right ..)
  let r := min t ε / 2
  have hr : r+r = min t ε := add_halves _
  refine ⟨r,half_pos (lt_min ht he),hr.le.trans (min_le_right _ _),fun i hi => ?_⟩
  have hb := ha.nominal _ hi
  have hg := hl i (.inl (hb.trans_le (le_max_left _ _)))
  rw [max_eq_left hb.le] at hg
  apply (mul_le_mul_of_nonneg_left (hr.le.trans (min_le_left _ _)) (Nat.cast_nonneg C)).trans_lt
  linarith

theorem next_zero (i : Fin d) :
    nextR k C r 0 a i = if i ∈ k.part.activate then r else a i - C*r := by
  simp [nextR,evaluate]

theorem eligible (hc : W ≤ C) (hk : k.Valid G J V H K W S Q T D)
    (ha : Eligible J k.part.waiting a u) (hr : 0 < r)
    (small : ∀ i ∈ J \ k.part.waiting, (C : ℝ)*(r+r) < a i) :
    Eligible J k.ref.remaining (nextR k C r 0 a) (u + r • liftRow k.dir) := by
  have hd := hk.select.1
  have hs (i) (hi : i ∈ k.part.waiting) : 0 ≤ (k.dir i : ℝ) := by
    exact_mod_cast (show 0 ≤ k.dir i from hd.sign i hi)
  have ht (i) (hi : i ∈ J \ k.part.waiting) :
      0 < a i - C*r ∧ a i - C*r ≤ u i + r*(k.dir i : ℝ) := by
    have hl : -(C : ℤ) ≤ k.dir i := by
      have hh : (k.dir i).natAbs ≤ C := (hd.norm _).trans hc
      omega
    have hb : -(C : ℝ) ≤ (k.dir i : ℝ) := by exact_mod_cast hl
    have he := mul_le_mul_of_nonneg_left hb hr.le
    have hm := mul_nonneg (Nat.cast_nonneg C : (0 : ℝ) ≤ C) hr.le
    constructor
    · linarith [small i hi]
    · linarith [ha.compare i hi]
  constructor
  · intro i hi
    change 0 ≤ u i + r * (k.dir i : ℝ)
    by_cases h : i ∈ k.part.waiting
    · exact add_nonneg (ha.actual i hi) (mul_nonneg hr.le (hs i h))
    · have e := ht _ (mem_sdiff.mpr ⟨hi,h⟩)
      exact e.1.le.trans e.2
  · intro i hi
    rw [next_zero]
    simp only [Stage.remaining,Segment.ref,Segment.atCount,mem_sdiff] at hi
    split
    · exact hr
    · exact (ht _ (mem_sdiff.mpr ⟨hi.1,by tauto⟩)).1
  · intro i hi
    rw [next_zero]
    simp only [Stage.remaining,Segment.ref,Segment.atCount,mem_sdiff] at hi
    change _ ≤ u i + r * (k.dir i : ℝ)
    split
    next h =>
      have hg : 1 ≤ (k.dir i : ℝ) := by
        have : 1 ≤ k.dir i := hd.gain _ h
        exact_mod_cast this
      exact (le_mul_of_one_le_right hr.le hg).trans (le_add_of_nonneg_left (ha.actual i hi.1))
    next h => exact (ht _ (mem_sdiff.mpr ⟨hi.1,by tauto⟩)).2

end Scan
end
end VASS.Ordinary.Raw.Terminal
