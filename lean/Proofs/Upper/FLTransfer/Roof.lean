import Proofs.Upper.FLPhysical.Geometry
import Proofs.Upper.RankEases.Basic
import Statements.OffsetFloor

/-! A bound on a full-rank sublist of stocks bounds every retained stock
after removing coordinates that stay strictly above the original roof.
The total change on the removed coordinates is also bounded. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer.RankSelection

private theorem mass_bound {d : ℕ} {T : Finset (Fin d)} {y : Stock d} {B : ℝ}
    (hB : 0 ≤ B) (hy : ∀ i ∈ T, y i ≤ B) :
    mass T y ≤ (d : ℝ) * B := by
  unfold mass
  calc
    ∑ i ∈ T, y i ≤ ∑ _i ∈ T, B := Finset.sum_le_sum hy
    _ = (T.card : ℝ) * B := by simp
    _ ≤ (d : ℝ) * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      have hcard : T.card ≤ d := by simpa using Finset.card_le_univ T
      exact_mod_cast hcard

theorem affine_roof {d D : ℕ} {V : Space d} {R T : Finset (Fin d)}
    {x : Stock d} {p : List (Stock d)} {W : ℝ}
    (hV : SmallKernel V D) (hRT : R ⊆ T) (hrank : rankOn V R = rankOn V T)
    (hmoves : ∀ v ∈ p, v ∈ V) (hpaid : Ledger.Paid T x p)
    (hW : 0 ≤ W) (hroof : Roof R x p W) :
    ∃ U : Finset (Fin d), R ⊆ U ∧ U ⊆ T ∧
      Roof U x p ((d : ℝ) * (2 * (Shift.cost d D 1 : ℝ) + 1) * W) ∧
      (∀ u, u <+: p → ∀ j ∈ T \ U, W < (x + u.sum) j) ∧
      travel (T \ U) [p.sum] ≤ 2 * (d : ℝ) * (Shift.cost d D 1 : ℝ) * W := by
  classical
  let A : ℝ := Shift.cost d D 1
  have hA : 0 ≤ A := Nat.cast_nonneg _
  let S : ℕ → Stock d := fun t => x + (p.take t).sum
  obtain ⟨a, ha, hm⟩ := extension_matrix hV hRT hrank
  have hmove (j : Fin d) (hj : j ∈ T) (t : ℕ) :
      S t j - S 0 j = ∑ i ∈ R, a j i * (S t i - S 0 i) := by
    have ht := List.take_prefix t p
    have hs := RankEases.sum_mem (K := V) (fun _ hz => hmoves _ (ht.subset hz))
    simpa [S] using hm (p.take t).sum hs j hj
  obtain ⟨b, hb⟩ := affine_center hA ha
    (fun t i hi => hpaid _ (List.take_prefix t p) i (hRT hi)) hmove
  have hcenter (u : List (Stock d)) (hu : u <+: p) (j : Fin d) (hj : j ∈ T) :
      |(x + u.sum) j - b j| ≤ A * W := by
    have htake : p.take u.length = u := by
      obtain ⟨v, rfl⟩ := hu
      rw [List.take_append_of_le_length le_rfl, List.take_length]
    have h := hb u.length j hj
    change |(x + (p.take u.length).sum) j - b j| ≤
      A * mass R (x + (p.take u.length).sum) at h
    rw [htake] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hroof u hu) hA)
  let U := T.filter fun j => j ∈ R ∨ b j ≤ (A + 1) * W
  have hRU : R ⊆ U := fun j hj => Finset.mem_filter.mpr ⟨hRT hj, Or.inl hj⟩
  have hUT : U ⊆ T := fun _ hj => (Finset.mem_filter.mp hj).1
  have hhigh (u : List (Stock d)) (hu : u <+: p) (j : Fin d) (hj : j ∈ T \ U) :
      W < (x + u.sum) j := by
    obtain ⟨hjT, hjU⟩ := Finset.mem_sdiff.mp hj
    have hb' : (A + 1) * W < b j :=
      lt_of_not_ge (fun h => hjU (Finset.mem_filter.mpr ⟨hjT, Or.inr h⟩))
    linarith only [hb', (abs_le.mp (hcenter u hu j hjT)).1]
  have hcap : Roof U x p ((d : ℝ) * (2 * A + 1) * W) := by
    intro u hu
    calc
      mass U (x + u.sum) ≤ (d : ℝ) * ((2 * A + 1) * W) := by
        apply mass_bound (by positivity)
        intro j hj
        obtain ⟨hjT, hjR | hb'⟩ := Finset.mem_filter.mp hj
        · have h : (x + u.sum) j ≤ mass R (x + u.sum) :=
            Finset.single_le_sum (fun i hi => hpaid u hu i (hRT hi)) hjR
          have hAW := mul_nonneg hA hW
          linarith only [h, hroof u hu, hAW]
        · linarith only [hb', (abs_le.mp (hcenter u hu j hjT)).2]
      _ = (d : ℝ) * (2 * A + 1) * W := (mul_assoc ..).symm
  refine ⟨U, hRU, hUT, hcap, hhigh, ?_⟩
  have hend (j : Fin d) (hj : j ∈ T \ U) : |p.sum j| ≤ 2 * A * W := by
    have hjT := (Finset.mem_sdiff.mp hj).1
    have h₀ : |x j - b j| ≤ A * W := by
      simpa using hcenter [] List.nil_prefix j hjT
    have h₁ := hcenter p (List.prefix_refl p) j hjT
    have h : |(x + p.sum) j - x j| ≤ A * W + A * W :=
      (abs_sub_le ((x + p.sum) j) (b j) (x j)).trans
        (add_le_add h₁ (by rwa [abs_sub_comm]))
    simpa [two_mul, add_mul] using h
  calc
    travel (T \ U) [p.sum] ≤ (d : ℝ) * (2 * A * W) := by
      apply mass_bound (by positivity)
      intro j hj
      simpa [expense, variation] using hend j hj
    _ = 2 * (d : ℝ) * A * W := by ring

end VASS.Ordinary.Raw.Terminal.Redemption.FL
