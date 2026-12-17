import Proofs.Upper.FLOffsets.Estimate

/-! A bounded string has few large readings relative to a positive
offset. After deleting those stretches the row attaining that
offset can be ignored throughout every remaining block. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d A K : ℕ} {W : Stretches d} {offset : Fin d → ℝ} {D : Finset (Fin d)}
    {a b : ℕ} {I : Finset ℕ}

theorem selected_count (g : Geometry W A offset) (h : Available W D a b)
    (est : StringEstimate W K) (hA : 2 ≤ A)
    (hr : ∀ i ∈ Finset.Ico a b, W.heights i ≤ normalization W D offset A K)
    (hI : I ⊆ Finset.Ico a b)
    (hbig : ∀ i ∈ I, normalization W D offset A K ≤ (3:ℝ)*A*scaleBound d A K*W.heights i) :
    I.card ≤ branchBound d A K := by
  let P := normalization W D offset A K
  let N : ℝ := 3*A*scaleBound d A K
  have hA' : 2 ≤ (A:ℝ) := by exact_mod_cast hA
  have hL : 1 ≤ (scaleBound d A K:ℝ) := one_le_scale
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hP : 0 < P := g.positive.trans_le (normalization_scale g)
  have hterm : ∀ i ∈ I, (1:ℝ) ≤ N*(W.heights i/P) := by
    intro i hi
    rw [← mul_div_assoc]
    exact (one_le_div hP).mpr (hbig i hi)
  have hs : (∑ i ∈ I, W.heights i/P) ≤ K*(1+3*(stockFactor d A:ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hI ?_).trans (string_weighted g h est hr)
    intro i hi _
    exact div_nonneg (g.positive.le.trans (g.high i ((Finset.mem_Ico.mp hi).2.trans_le h.ends))) hP.le
  have hc : (I.card:ℝ) ≤ (branchBound d A K:ℝ) := by
    calc
      (I.card:ℝ) = ∑ _ ∈ I, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ I, N*(W.heights i/P) := Finset.sum_le_sum hterm
      _ ≤ N*(K*(1+3*(stockFactor d A:ℝ))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hs hN
      _ = _ := by simp only [N,branchBound,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
                  ring
  exact_mod_cast hc

noncomputable def mediumIndices (W : Stretches d) (D : Finset (Fin d))
    (offset : Fin d → ℝ) (A a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter fun i => offsetCap W D offset ≤ (2:ℝ)*A*W.heights i

theorem small_offset_count (g : Geometry W A offset) (h : Available W D a b)
    (est : StringEstimate W K) (hA : 2 ≤ A)
    (hr : ∀ i ∈ Finset.Ico a b, W.heights i ≤ normalization W D offset A K)
    (hs : offsetCap W D offset ≤ 2*W.scale) :
    b-a ≤ branchBound d A K := by
  have hA' : 2 ≤ (A:ℝ) := by exact_mod_cast hA
  have hL : 0 ≤ (scaleBound d A K:ℝ) := by positivity
  have hc := selected_count g h est hA hr (I:=Finset.Ico a b) (fun _ hi => hi)
    (fun i hi => by
      have hm := g.high i ((Finset.mem_Ico.mp hi).2.trans_le h.ends)
      have hh : offsetCap W D offset+W.scale ≤ 3*(A:ℝ)*W.heights i := by
        have hA₁ : 1 ≤ (A:ℝ) := by linarith
        have h := le_mul_of_one_le_left (g.positive.le.trans hm) hA₁
        linarith only [h,hm,hs]
      unfold normalization
      calc
        _ ≤ (scaleBound d A K:ℝ)*(3*A*W.heights i) := mul_le_mul_of_nonneg_left hh hL
        _ = _ := by ring)
  simpa only [Nat.card_Ico] using hc

theorem medium_count (g : Geometry W A offset) (h : Available W D a b)
    (est : StringEstimate W K) (hA : 2 ≤ A)
    (hr : ∀ i ∈ Finset.Ico a b, W.heights i ≤ normalization W D offset A K)
    (hs : 2*W.scale < offsetCap W D offset) :
    (mediumIndices W D offset A a b).card ≤ branchBound d A K := by
  have hL : 0 ≤ (scaleBound d A K:ℝ) := by positivity
  apply selected_count g h est hA hr (Finset.filter_subset _ _)
  intro i hi
  have hh := (Finset.mem_filter.mp hi).2
  have he : offsetCap W D offset+W.scale ≤ 3*(A:ℝ)*W.heights i := by
    linarith only [hs,hh]
  unfold normalization
  calc
    _ ≤ (scaleBound d A K:ℝ)*(3*A*W.heights i) := mul_le_mul_of_nonneg_left he hL
    _ = _ := by ring

theorem remove_row (g : Geometry W A offset) (h : Available W D a b)
    (hbig : 2*W.scale < offsetCap W D offset)
    (hlen : ∀ i ∈ Finset.Ico a b, (2:ℝ)*A*W.heights i < offsetCap W D offset) :
    ∃ j ∈ D \ W.basis, Available W (D.erase j) a b ∧
      ((D.erase j) \ W.basis).card < (D \ W.basis).card := by
  obtain ⟨j,hj,hval⟩ := offsetCap_attained
    ((mul_pos (by norm_num : (0:ℝ)<2) g.positive).trans hbig)
  have hjD := Finset.mem_sdiff.mp hj
  refine ⟨j,hj,⟨?_,(Finset.erase_subset _ _).trans h.subset,h.ordered,h.ends,?_⟩,?_⟩
  · intro i hi
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hjD.2 hi,h.retains hi⟩
  · intro i hi k hk hk'
    have hi' := Finset.mem_sdiff.mp hi
    by_cases eq : i = j
    · subst i
      obtain ⟨n,hn,hl,hr⟩ := cut_in_stretch h.ordered h.ends hk hk'
      have hm := g.maximum n ((Finset.mem_Ico.mp hn).2.trans_le h.ends) k hl hr
      have haf := (abs_le.mp (g.affine k j (Finset.mem_sdiff.mpr ⟨hi'.1,hjD.2⟩))).1
      have he := mul_le_mul_of_nonneg_left hm (show 0 ≤ (A:ℝ) by positivity)
      linarith only [hval,haf,he,hlen n hn,hbig]
    · exact h.removed i (Finset.mem_sdiff.mpr ⟨hi'.1,
        fun hiD => hi'.2 (Finset.mem_erase.mpr ⟨eq,hiD⟩)⟩) k hk hk'
  have e : (D.erase j) \ W.basis = (D \ W.basis).erase j := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_sdiff]
    tauto
  rw [e]
  exact Finset.card_lt_card (Finset.erase_ssubset hj)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
