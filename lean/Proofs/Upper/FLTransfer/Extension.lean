import Proofs.Upper.MassRank.Theorem
import Statements.RankSelection

/-! FL §3.1. Fix a row of uniformly bounded coefficients for every
test determined by the retained projection. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Travel Linear Linear.Ordered Linear.Grouping Equations Linear.Minor
open Outer.RankSelection

theorem extension_row {d L : ℕ} {V : Space d} {R T : Finset (Fin d)} {j : Fin d}
    (hs : SmallKernel V L) (hr : R ⊆ T) (he : rankOn V R = rankOn V T) (hj : j ∈ T) :
    ∃ a : Fin d → ℝ, (∀ i, |a i| ≤ (Shift.cost d L 1 : ℝ)) ∧
      (∀ v ∈ V, v j = ∑ i ∈ R, a i * v i) := by
  classical
  obtain ⟨H,W,⟨S,hS,hH⟩,rfl⟩ := hs
  let A : S → Price d := fun a => a.1
  have hspan : Submodule.span ℝ (liftRow '' S) = spanOver ℝ A := by
    unfold spanOver
    congr 1
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.1,u.2,rfl⟩
  rw [← hH,hspan] at he ⊢
  let U := W ∪ R
  obtain ⟨h,⟨r,c,_,hn⟩,hm⟩ := maximum (Shift.erase U A) (fun _ => True)
  have hc (k) : c k ∈ U := by
    by_contra hk
    apply hn
    apply Matrix.det_eq_zero_of_column_eq_zero k
    intro i
    exact if_neg hk
  have hdet : (square A r c).det ≠ 0 := by
    have eq : square (Shift.erase U A) r c = square A r c := by
      ext i k
      exact if_pos (hc k)
    rwa [eq] at hn
  have hb : (1 : ℝ) ≤ (Shift.cost d L 1 : ℝ) := by
    norm_cast
    exact Nat.le_add_right _ _
  by_cases hselected : ∃ k, c k = j
  · obtain ⟨k,rfl⟩ := hselected
    by_cases hjR : c k ∈ R
    · refine ⟨fun i => if i = c k then 1 else 0, ?_, ?_⟩
      · intro i
        change |(if i = c k then (1 : ℝ) else 0)| ≤ (Shift.cost d L 1 : ℝ)
        split
        · simpa using hb
        · simp
      · intro v hv
        rw [sum_eq_single (c k)]
        · simp
        · intro i _ hi
          simp [hi]
        · exact fun h => (h hjR).elim
    · have hw : c k ∈ W := (mem_union.mp (hc k)).resolve_right hjR
      refine ⟨0, fun _ => ?_, fun v hv => by simp [hv.2 _ hw]⟩
      simp
  let Δ : ℝ := ((square (A ∘ r) id c).det : ℤ)
  have hdet' : (square (A ∘ r) id c).det ≠ 0 := hdet
  have hΔ : 1 ≤ |Δ| := lower_one (z := (square (A ∘ r) id c).det) (by exact_mod_cast hdet')
  have hnΔ : Δ ≠ 0 := by
    intro hz
    rw [hz,abs_zero] at hΔ
    norm_num at hΔ
  let z := cof (A ∘ r) id (front j c)
  let μ (k : Fin h) : ℝ := -(z k.succ : ℝ) / Δ
  have hfit : Fits L (A ∘ r) := fun k => hS (r k).1 (r k).2
  have hμ (k) : |μ k| ≤ (minorSize d L : ℝ) := by
    rw [show μ k = -(z k.succ : ℝ) / Δ from rfl,abs_div,abs_neg]
    exact (div_le_self (abs_nonneg _) hΔ).trans
      (lift_bound (cof_le (Equations.bound hfit) id (front j c) k.succ))
  let a (i : Fin d) : ℝ := ∑ k, if c k = i then μ k else 0
  refine ⟨a, ?_, ?_⟩
  · intro i
    calc
      |a i| ≤ ∑ k, |if c k = i then μ k else 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin h, (minorSize d L : ℝ) := sum_le_sum (fun k _ => by
        split
        · exact hμ k
        · simp)
      _ = ((h * minorSize d L : ℕ) : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ (Shift.cost d L 1 : ℝ) := by
        have hd : h ≤ d := by simpa using Fintype.card_le_of_injective c (square_cols hdet)
        exact Nat.cast_le.mpr (by
          unfold Shift.cost
          simpa using (Nat.mul_le_mul_right (minorSize d L) hd).trans (Nat.le_add_left _ _))
  intro v hv
  obtain ⟨y,hy,hyc⟩ := projection hdet v
  have hv' := hv.1
  have hy' := span_le hy
  have hym : mask U y = mask U v := by
    apply sub_eq_zero.mp
    exact zero_of_projection hn _ (vanishes hn hm
      ((spanOver ℝ (Shift.erase U A)).sub_mem (Shift.masked U hy') (Shift.masked U hv')))
      (fun k => by simp only [Pi.sub_apply,mask_apply,if_pos (hc k),hyc,sub_self])
  have hyu (i) (hi : i ∈ U) : y i = v i := by
    simpa [mask_apply,hi] using congrFun hym i
  have hyV : y ∈ silentSpace (spanOver ℝ A) W := ⟨hy',fun i hi =>
    (hyu i (mem_union_left _ hi)).trans (hv.2 i hi)⟩
  have hyj := ((rank_iff hr).mp he) y hyV v hv
    (fun i hi => hyu i (mem_union_right _ hi)) j hj
  have hsize : ∀ m, Has (A ∘ r) (fun _ => True) m → m ≤ h := by
    rintro m ⟨s,t,_,hn₀⟩
    simpa using Fintype.card_le_of_injective s (square_rows hn₀)
  have eq := vanishes hdet' hsize hy j
  rw [rows,if_neg hselected,value_place,Fin.sum_univ_succ,front_zero,cof_zero] at eq
  simp only [front_succ] at eq
  have hyμ : y j = ∑ k, μ k * v (c k) := by
    apply mul_right_cancel₀ hnΔ
    rw [sum_mul]
    have hk (k : Fin h) : μ k * v (c k) * Δ = -((z k.succ : ℝ) * y (c k)) := by
      rw [← hyc k]
      dsimp [μ]
      field_simp
    simp_rw [hk, sum_neg_distrib]
    rw [mul_comm (y j) Δ]
    exact eq_neg_of_add_eq_zero_left eq
  rw [← hyj,hyμ]
  simp only [a, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases hk : c k ∈ R
  · rw [sum_eq_single (c k)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun h => (h hk).elim
  · rw [hv.2 (c k) ((mem_union.mp (hc k)).resolve_right hk),mul_zero]
    apply Eq.symm
    exact sum_eq_zero fun i hi => by simp [show c k ≠ i from fun h => hk (h ▸ hi)]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
