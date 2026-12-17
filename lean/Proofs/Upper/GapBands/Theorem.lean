import Proofs.Upper.GapBands.Levels

/-! At most d coordinates can lose a monotone property. Use
the free transition among d+1 consecutive ones at an entrance,
and later also for the labels of a sequence of gaps. -/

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

theorem empty_band : EmptyBand := by
  intro d T f hf
  by_contra! hh
  have h₁ (n : Fin (d+1)) : ∃ i ∈ T, f i n ∧ ¬ f i (n.val+1) := hh _ (Nat.le_of_lt_succ n.isLt)
  choose g hg hg₀ hg₁ using h₁
  obtain ⟨i,j,hne,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  rcases lt_or_gt_of_ne hne with hl|hl
  · apply hg₁ i
    exact hf _ (hg i) _ _ hl (hij.symm ▸ hg₀ j)
  apply hg₁ j
  exact hf _ (hg j) _ _ hl (hij ▸ hg₀ i)

theorem Thresholds.Valid.split (hb : B.Valid d C L U₀ H₀)
    (T : Finset (Fin d)) (x : Stock d) :
    ∃ n ≤ d, ∃ R ⊆ T, mass R x ≤ B.small n 0 ∧
      ∀ i ∈ T \ R, B.high n ≤ x i := by
  obtain ⟨n,hn,he⟩ := empty_band T (fun i n => x i ≤ B.high n)
    (fun _ _ _ _ hj h => h.trans (hb.decreasing hj))
  let R := T.filter fun i => x i ≤ B.high (n+1)
  refine ⟨n,hn,R,Finset.filter_subset ..,?_,?_⟩
  · apply le_trans _ (hb.gap n)
    have h : mass R x ≤ ∑ _i ∈ R, B.high (n+1) :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    rw [Finset.sum_const,nsmul_eq_mul] at h
    have hcard : R.card ≤ d := by simpa using Finset.card_le_univ R
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hb.positive _).le)
  intro i hi
  obtain ⟨hi,h'⟩ := Finset.mem_sdiff.mp hi
  exact le_of_not_gt fun h => h' (Finset.mem_filter.mpr ⟨hi,he i hi h.le⟩)

theorem opening_band : OpeningBand := by
  intro d C L B T x p U H hb hm ht
  obtain ⟨n,hn,R,hR,hx,ho⟩ := hb.split T x
  refine ⟨n,hn,R,⟨hR,fun hh => ?_⟩,hx,ho,?_⟩
  · have he : T = R := Finset.Subset.antisymm hh hR
    rw [he] at hm
    exact (hb.low n).2.not_ge (hm.trans hx)
  intro i hi
  have h := ((le_travel (Finset.mem_sdiff.mp hi).1 p).trans ht).trans
    ((hb.decreasing (show n ≤ d+1 by omega)).trans (ho i hi))
  linarith only [(abs_le.mp (Ledger.abs_sum p i)).1,h]

theorem Thresholds.Valid.rank_drop (hb : B.Valid d C L U₀ H₀)
    (hr : R ⊆ T) (hx : mass R x ≤ B.small n 0)
    (hf : RankFloor V T x p H₀) :
    rankOn V R < rankOn V T := by
  apply lt_of_le_of_ne (rankOn_mono V hr)
  intro he
  exact (hb.low n).2.not_ge ((hf R hr he).start.trans hx)

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
