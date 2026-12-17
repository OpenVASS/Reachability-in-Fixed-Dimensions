import Proofs.Upper.FLOffsets.Geometry
import Mathlib.Tactic.FieldSimp

/-! Normalize large stretches separately, then apply the same price
estimate to a single remaining string. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d A K : ℕ} {W : Stretches d} {offset : Fin d → ℝ} {D : Finset (Fin d)}
    {a b : ℕ}

theorem one_le_scale : 1 ≤ (scaleBound d A K:ℝ) := by
  have h : 0 ≤ (8:ℝ)*K*stockFactor d A := by positivity
  simp only [scaleBound,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem read_factor (g : Geometry W A offset) (h : Available W D a b)
    {y : ℝ} {k : ℕ} (hr : W.read W.basis k ≤ y) (hb : offsetCap W D offset ≤ y) :
    W.read D k ≤ (stockFactor d A:ℝ)*y := by
  refine (g.read_cap h.retains h.subset k).trans ?_
  calc
    _ ≤ (1+(d:ℝ)*A)*y + d*y := by
      exact add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
        (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by simp only [stockFactor,Nat.cast_add,Nat.cast_mul,Nat.cast_one]; ring

noncomputable def largeIndices (W : Stretches d) (D : Finset (Fin d)) (offset : Fin d → ℝ)
    (A K a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter fun i =>
    (scaleBound d A K:ℝ)*(offsetCap W D offset+W.scale) < W.heights i

theorem large_count (g : Geometry W A offset) (h : Available W D a b)
    (est : StringEstimate W K) (hA : 2 ≤ A) :
    (largeIndices W D offset A K a b).card ≤ branchBound d A K := by
  let I := largeIndices W D offset A K a b
  let C : ℝ := stockFactor d A
  let L : ℝ := scaleBound d A K
  let B := offsetCap W D offset
  have hL₁ : 1 ≤ L := one_le_scale
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hB : 0 ≤ B := offsetCap_nonneg
  by_cases hI : I.Nonempty
  · have hsub : I ⊆ Finset.Ico a b := Finset.filter_subset _ _
    have high (i : ℕ) (hi : i ∈ I) : L*(B+W.scale) < W.heights i :=
      (Finset.mem_filter.mp hi).2
    have hheight (i : ℕ) (hi : i ∈ I) : W.scale ≤ W.heights i :=
      g.high i ((Finset.mem_Ico.mp (hsub hi)).2.trans_le h.ends)
    let weight := fun i => 1/W.heights i
    have hfit : ∀ i ∈ I, Fits W D (W.cuts i) (W.cuts (i+1)) (weight i) C := by
      intro i hi
      have hM := g.positive.trans_le (hheight i hi)
      have hBr : B ≤ W.heights i :=
        ((le_add_of_nonneg_right g.positive.le).trans
          (le_mul_of_one_le_left (add_nonneg hB g.positive.le) hL₁)).trans (high i hi).le
      refine ⟨div_pos zero_lt_one hM,one_div_le_one_div_of_le g.positive (hheight i hi),?_⟩
      intro k hk hk'
      have hR := g.maximum i ((Finset.mem_Ico.mp (hsub hi)).2.trans_le h.ends) k hk hk'
      simp only [weight,one_div_mul_eq_div]
      exact ⟨(div_le_one hM).mpr hR,(div_le_iff₀ hM).mpr (read_factor g h hR hBr)⟩
    have hsum : (∑ i ∈ I, weight i * (W.read D (W.cuts i) + W.read D (W.cuts (i+1)))) ≤
        (I.card:ℝ)*(2*C/L) := by
      calc
        _ ≤ ∑ i ∈ I, 2*C/L := by
          apply Finset.sum_le_sum
          intro i hi
          have hM := g.positive.trans_le (hheight i hi)
          have hn := (Finset.mem_Ico.mp (hsub hi)).2.trans_le h.ends
          have hs₁ : W.read W.basis (W.cuts i) ≤ B+W.scale :=
            (g.endpoint i hn.le).trans (le_add_of_nonneg_left hB)
          have hs₂ : W.read W.basis (W.cuts (i+1)) ≤ B+W.scale :=
            (g.endpoint (i+1) hn).trans (le_add_of_nonneg_left hB)
          have hh := add_le_add (read_factor g h hs₁ (le_add_of_nonneg_right g.positive.le))
            (read_factor g h hs₂ (le_add_of_nonneg_right g.positive.le))
          simp only [weight,one_div_mul_eq_div]
          apply (div_le_iff₀ hM).mpr
          refine hh.trans ?_
          have hscale := mul_le_mul_of_nonneg_left (high i hi).le
            (show 0 ≤ (2*C/L) from div_nonneg (by positivity) hL.le)
          calc
            _ = (2*C/L)*(L*(B+W.scale)) := by field_simp; ring
            _ ≤ _ := hscale
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    have heval := est.separate D a b h I hI hsub weight C ((I.card:ℝ)*(2*C/L)) hfit hsum
    have hweights : (∑ i ∈ I, weight i * W.heights i) = (I.card:ℝ) := by
      calc
        _ = ∑ _ ∈ I, (1:ℝ) := Finset.sum_congr rfl fun i hi =>
          div_mul_cancel₀ _ (g.positive.trans_le (hheight i hi)).ne'
        _ = _ := by simp
    rw [hweights] at heval
    have hsmall : (K:ℝ)*(2*C/L) ≤ 1/2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hL).mpr
      have he : L = 8*(K:ℝ)*C+2 := by simp [L,C,scaleBound]
      have hk : 0 ≤ (K:ℝ)*C := mul_nonneg (by positivity) hC
      rw [he]
      linarith only [hk]
    have hadd : (I.card:ℝ) ≤ 2*(K:ℝ)*(1+C) := by
      have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (I.card:ℝ) by positivity)
      rw [mul_add,mul_left_comm (K:ℝ) (I.card:ℝ)] at heval
      linarith only [heval,hh]
    have hA' : 2 ≤ (A:ℝ) := by exact_mod_cast hA
    have hAL : 2 ≤ (3:ℝ)*A*L := by
      calc 2 ≤ (3:ℝ)*A := by linarith
           _ ≤ _ := le_mul_of_one_le_right (by positivity) hL₁
    have hb' : (I.card:ℝ) ≤ (branchBound d A K:ℝ) := by
      simp only [branchBound,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      change (I.card:ℝ) ≤ 3*A*L*K*(1+3*C)
      calc
        _ ≤ 2*(K:ℝ)*(1+C) := hadd
        _ ≤ (3*A*L)*(K:ℝ)*(1+C) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAL (by positivity)) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast hb'
  have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
  change I.card ≤ _
  simp [he]

noncomputable def normalization (W : Stretches d) (D : Finset (Fin d))
    (offset : Fin d → ℝ) (A K : ℕ) :=
  (scaleBound d A K:ℝ)*(offsetCap W D offset+W.scale)

theorem normalization_scale (g : Geometry W A offset) :
    W.scale ≤ normalization W D offset A K :=
  (le_add_of_nonneg_left offsetCap_nonneg).trans
    (le_mul_of_one_le_left (add_nonneg offsetCap_nonneg g.positive.le) one_le_scale)

theorem string_weighted (g : Geometry W A offset) (h : Available W D a b)
    (est : StringEstimate W K)
    (hr : ∀ i ∈ Finset.Ico a b, W.heights i ≤ normalization W D offset A K) :
    (∑ i ∈ Finset.Ico a b, W.heights i / normalization W D offset A K) ≤
      (K:ℝ)*(1+3*(stockFactor d A:ℝ)) := by
  let C : ℝ := stockFactor d A
  let P := normalization W D offset A K
  have hs : W.scale ≤ P := normalization_scale g
  have hP : 0 < P := g.positive.trans_le hs
  have hB : offsetCap W D offset ≤ P :=
    (le_add_of_nonneg_right g.positive.le).trans
      (le_mul_of_one_le_left (add_nonneg offsetCap_nonneg g.positive.le) one_le_scale)
  have hfit : Fits W D (W.cuts a) (W.cuts b) (1/P) C := by
    refine ⟨div_pos zero_lt_one hP,one_div_le_one_div_of_le g.positive hs,?_⟩
    intro k hl ht
    have hm := g.string_max h.ordered h.ends hr hl ht
    simp only [one_div_mul_eq_div]
    exact ⟨(div_le_one hP).mpr hm,(div_le_iff₀ hP).mpr (read_factor g h hm hB)⟩
  have hl := read_factor g h ((g.endpoint a (h.ordered.le.trans h.ends)).trans hs) hB
  have hh := read_factor g h ((g.endpoint b h.ends).trans hs) hB
  have hends : (1/P)*(W.read D (W.cuts a)+W.read D (W.cuts b)) ≤ 2*C := by
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hP).mpr
    linarith only [hl,hh]
  have he := est.whole D a b h (1/P) C (2*C) hfit hends
  simp only [one_div_mul_eq_div] at he
  exact he.trans (le_of_eq (by change (K:ℝ)*(1+C+2*C) = K*(1+3*C); ring))

end VASS.Ordinary.Raw.Terminal.Redemption.FL
