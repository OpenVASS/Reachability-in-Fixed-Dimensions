import Statements.FLOffsets
import Proofs.Upper.OmitTests.Mass
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Affine offsets bound the retained stock. A positive maximal
offset is attained at a row outside the basis. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d A : ℕ} {W : Stretches d} {offset : Fin d → ℝ} {D : Finset (Fin d)}
    {a b p q k : ℕ} {C : ℝ}

private noncomputable def offsets (W : Stretches d) (D : Finset (Fin d))
    (offset : Fin d → ℝ) : Finset ℝ := insert 0 ((D \ W.basis).image offset)

noncomputable def offsetCap (W : Stretches d) (D : Finset (Fin d)) (offset : Fin d → ℝ) :=
  (offsets W D offset).max' (by
    classical
    simp [offsets])

theorem offsetCap_nonneg : 0 ≤ offsetCap W D offset := by
  classical
  exact Finset.le_max' _ _ (by simp [offsets])

theorem offset_le_cap {j : Fin d} (hj : j ∈ D \ W.basis) :
    offset j ≤ offsetCap W D offset := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))

theorem offsetCap_attained (h : 0 < offsetCap W D offset) :
    ∃ j ∈ D \ W.basis, offset j = offsetCap W D offset := by
  classical
  have hh := Finset.max'_mem (offsets W D offset) (by simp [offsets])
  rcases Finset.mem_insert.mp hh with e|hm
  · exact False.elim (h.ne' e)
  exact Finset.mem_image.mp hm

theorem Geometry.read_nonneg (g : Geometry W A offset) (hD : D ⊆ W.tests) (k : ℕ) :
    0 ≤ W.read D k :=
  mass_nonneg fun j hj => g.paid k j (hD hj)

theorem Geometry.read_cap (g : Geometry W A offset) (hR : W.basis ⊆ D)
    (hD : D ⊆ W.tests) (k : ℕ) :
    W.read D k ≤ (1+(d:ℝ)*A)*W.read W.basis k + d*offsetCap W D offset := by
  have h : ∀ j ∈ D \ W.basis,
      W.stock k j ≤ (A:ℝ)*W.read W.basis k + offsetCap W D offset := by
    intro j hj
    have hj' := Finset.mem_sdiff.mp hj
    have he := (abs_le.mp (g.affine k j (Finset.mem_sdiff.mpr ⟨hD hj'.1,hj'.2⟩))).2
    linarith only [he,offset_le_cap (offset:=offset) hj]
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hc : ((D \ W.basis).card:ℝ) ≤ d := by
    exact_mod_cast (show (D \ W.basis).card ≤ d by
      simpa using Finset.card_le_univ (D \ W.basis))
  have hnn := g.read_nonneg g.subset k
  have hh : (D \ W.basis).card * ((A:ℝ)*W.read W.basis k + offsetCap W D offset) ≤
      (d:ℝ)*((A:ℝ)*W.read W.basis k + offsetCap W D offset) :=
    mul_le_mul_of_nonneg_right hc (add_nonneg (mul_nonneg (by positivity) hnn) offsetCap_nonneg)
  have e : W.read D k = W.read W.basis k + W.read (D \ W.basis) k := by
    unfold Stretches.read mass
    rw [add_comm,Finset.sum_sdiff hR]
  rw [e]
  change W.read W.basis k + ∑ j ∈ D \ W.basis, W.stock k j ≤ _
  calc
    _ ≤ W.read W.basis k + (d:ℝ)*((A:ℝ)*W.read W.basis k + offsetCap W D offset) :=
      add_le_add le_rfl (hs.trans hh)
    _ = _ := by ring

theorem Geometry.cuts_mono (g : Geometry W A offset) (hi : a ≤ b) (hb : b ≤ W.count) :
    W.cuts a ≤ W.cuts b := by
  rcases lt_or_eq_of_le hi with h|rfl
  · exact (g.ordered h hb).le
  exact le_rfl

theorem Available.subrange (h : Available W D a b) (g : Geometry W A offset)
    (hp : a ≤ p) (hq : q ≤ b) (hpq : p < q) :
    Available W D p q :=
  ⟨h.retains,h.subset,hpq,hq.trans h.ends,
    fun j hj _ hl hr => h.removed j hj _
      ((g.cuts_mono hp (hpq.le.trans (hq.trans h.ends))).trans hl)
      (hr.trans (g.cuts_mono hq h.ends))⟩

theorem cut_in_stretch (hab : a < b)
    (hb : b ≤ W.count) (hl : W.cuts a ≤ k) (hr : k ≤ W.cuts b) :
    ∃ i ∈ Finset.Ico a b, W.cuts i ≤ k ∧ k ≤ W.cuts (i+1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : W.cuts b ≤ k
    · exact ⟨b,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,h,hr⟩
    have hab' : a < b := by
      by_contra hn
      have e : a = b := by omega
      exact h (e ▸ hl)
    obtain ⟨i,hi,ha,hi'⟩ := ih hab' (by omega) (by omega)
    have hi₀ := Finset.mem_Ico.mp hi
    exact ⟨i,Finset.mem_Ico.mpr ⟨hi₀.1,by omega⟩,ha,hi'⟩

theorem Geometry.string_max (g : Geometry W A offset) (hab : a < b) (hb : b ≤ W.count)
    (hC : ∀ i ∈ Finset.Ico a b, W.heights i ≤ C)
    (hl : W.cuts a ≤ k) (hr : k ≤ W.cuts b) : W.read W.basis k ≤ C := by
  obtain ⟨i,hi,h₁,h₂⟩ := cut_in_stretch hab hb hl hr
  exact (g.maximum i ((Finset.mem_Ico.mp hi).2.trans_le hb) k h₁ h₂).trans (hC i hi)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
