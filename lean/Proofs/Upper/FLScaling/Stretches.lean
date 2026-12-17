import Proofs.Upper.FLScaling.Endpoints
import Proofs.Upper.FLOffsets.Geometry

/-! The two uses of FL (4) share the same scaling on the fixed
timeline. Each peak uses the coefficient of its own piece. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n A : ℕ} {W : Stretches d} {D : Finset (Fin d)}
    {a b : ℕ} {C E : ℝ} {offset : Fin d → ℝ}

theorem Scaling.Placement.mass_bounds {X : Scaling n} (h : X.Placement W D a b C)
    (hC : 0 ≤ C) (t : ℕ) :
    mass Finset.univ (X.input D W.stock t) ≤ C ∧
      mass Finset.univ (X.output D W.stock t) ≤ C := by
  rw [X.input_mass,X.output_mass]
  classical
  by_cases ht : ∃ i ∈ X.parts, t ∈ X.steps i
  · obtain ⟨i,hi,hi'⟩ := ht
    have hs := Scaling.mem_steps.mp hi'
    rw [X.weight_eq hi hi']
    have hf := (h.fits i hi).2.2
    exact ⟨(hf t hs.1 hs.2.le).2,(hf (t+1) (hs.1.trans (Nat.le_succ _)) hs.2).2⟩
  simp only [X.weight_zero (fun i hi he => ht ⟨i,hi,he⟩),zero_mul]
  exact ⟨hC,hC⟩

theorem Scaling.peak_input_mass (X : Scaling n) (g : Geometry W A offset)
    (h : W.basis ⊆ D) {i : ℕ} (hi : i < W.count) :
    mass W.basis (X.input D W.stock (W.peaks i)) = X.weight (W.peaks i) * W.heights i := by
  have e := (g.peak i hi).2.2
  rw [e]
  unfold Stretches.read mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => if_pos (h hj)

theorem separate_scaling (g : Geometry W A offset) (h : Available W D a b)
    (hn : W.cuts b ≤ n) (I : Finset ℕ) (hs : I ⊆ Finset.Ico a b) (weight : ℕ → ℝ)
    (hf : ∀ i ∈ I, Fits W D (W.cuts i) (W.cuts (i+1)) (weight i) C)
    (he : (∑ i ∈ I, weight i * (W.read D (W.cuts i) + W.read D (W.cuts (i+1)))) ≤ E) :
    ∃ X : Scaling n, X.Placement W D a b C ∧ X.endpointFee D W.stock ≤ E ∧
      ∀ i ∈ I, X.weight (W.peaks i) = weight i := by
  have hi (i : ℕ) (hm : i ∈ I) : a ≤ i ∧ i < b := Finset.mem_Ico.mp (hs hm)
  have ends (i : ℕ) (hm : i ∈ I) : W.cuts (i+1) ≤ W.cuts b :=
    g.cuts_mono (hi i hm).2 h.ends
  have proper (i : ℕ) (hm : i ∈ I) : W.cuts i < W.cuts (i+1) :=
    g.ordered (Nat.lt_succ_self i) ((hi i hm).2.trans_le h.ends)
  have disjoint (i : ℕ) (hi₁ : i ∈ I) (j : ℕ) (hj : j ∈ I) (hne : i ≠ j) :
      Disjoint (Finset.Ico (W.cuts i) (W.cuts (i+1))) (Finset.Ico (W.cuts j) (W.cuts (j+1))) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have hki := Finset.mem_Ico.mp hk
    have hkj := Finset.mem_Ico.mp hk'
    rcases lt_or_gt_of_ne hne with hij|hji
    · have hg := g.cuts_mono hij ((hi j hj).2.le.trans h.ends)
      exact (not_lt_of_ge (hg.trans hkj.1)) hki.2
    · have hg := g.cuts_mono hji ((hi i hi₁).2.le.trans h.ends)
      exact (not_lt_of_ge (hg.trans hki.1)) hkj.2
  let X : Scaling n :=
    ⟨I,W.cuts,fun i => W.cuts (i+1),weight,proper,fun i hm => (ends i hm).trans hn,disjoint,
      fun i hm => (hf i hm).1.le⟩
  refine ⟨X,⟨?_,?_,hf⟩,?_,?_⟩
  · exact (Finset.card_le_card hs).trans
      (by simpa only [Nat.card_Ico] using (Nat.sub_le b a).trans h.ends)
  · exact fun i hm => ⟨g.cuts_mono (hi i hm).1 ((hi i hm).2.le.trans h.ends),ends i hm⟩
  · rw [X.endpointFee_eq]
    exact he
  intro i hm
  have hp := g.peak i ((hi i hm).2.trans_le h.ends)
  exact X.weight_eq hm (Scaling.mem_steps.mpr ⟨hp.1.le,hp.2.1⟩)

theorem whole_scaling (g : Geometry W A offset) (h : Available W D a b)
    (hn : W.cuts b ≤ n) (weight : ℝ) (hf : Fits W D (W.cuts a) (W.cuts b) weight C)
    (he : weight * (W.read D (W.cuts a)+W.read D (W.cuts b)) ≤ E) :
    ∃ X : Scaling n, X.Placement W D a b C ∧ X.endpointFee D W.stock ≤ E ∧
      ∀ i ∈ Finset.Ico a b, X.weight (W.peaks i) = weight := by
  have disjoint (i : ℕ) (hi : i ∈ ({0} : Finset ℕ)) (j : ℕ) (hj : j ∈ ({0} : Finset ℕ))
      (hne : i ≠ j) : Disjoint (Finset.Ico (W.cuts a) (W.cuts b))
        (Finset.Ico (W.cuts a) (W.cuts b)) := by
    simp only [Finset.mem_singleton] at hi hj
    exact False.elim (hne (hi.trans hj.symm))
  let X : Scaling n :=
    ⟨{0},fun _ => W.cuts a,fun _ => W.cuts b,fun _ => weight,
      fun _ _ => g.ordered h.ordered h.ends,fun _ _ => hn,disjoint,fun _ _ => hf.1.le⟩
  refine ⟨X,⟨?_,fun _ _ => ⟨le_rfl,le_rfl⟩,fun _ _ => hf⟩,?_,?_⟩
  · change ({0} : Finset ℕ).card ≤ W.count
    rw [Finset.card_singleton]
    exact (Nat.zero_lt_of_lt h.ordered).trans_le h.ends
  · rw [X.endpointFee_eq]
    simpa only [X,Finset.sum_singleton] using he
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  have hp := g.peak i (hi'.2.trans_le h.ends)
  have h₁ := g.cuts_mono hi'.1 (hi'.2.le.trans h.ends)
  have h₂ := g.cuts_mono hi'.2 h.ends
  exact X.weight_eq (by simp [X] : 0 ∈ X.parts)
    (Scaling.mem_steps.mpr ⟨h₁.trans hp.1.le,hp.2.1.trans_le h₂⟩)

/-- FL (4) for an arbitrary collection of disjoint pieces on the original timeline. -/
def PeakEstimate (W : Stretches d) (n K : ℕ) : Prop :=
  ∀ D a b, Available W D a b → ∀ (X : Scaling n) (I : Finset ℕ),
    I.Nonempty → I ⊆ Finset.Ico a b → (∀ i ∈ I, 0 < X.weight (W.peaks i)) →
    ∀ (C E : ℝ), 0 ≤ C → 0 ≤ E → X.Placement W D a b C → X.endpointFee D W.stock ≤ E →
      (∑ i ∈ I, X.weight (W.peaks i) * W.heights i) ≤ (K:ℝ)*(1+C+E)

theorem PeakEstimate.string {K : ℕ} (h : PeakEstimate W n K) (g : Geometry W A offset)
    (hn : W.cuts W.count ≤ n) : StringEstimate W K := by
  constructor
  · intro D a b hav I hI hs weight C E hf he
    obtain ⟨X,hx,hfee,hw⟩ := separate_scaling g hav
      ((g.cuts_mono hav.ends le_rfl).trans hn) I hs weight hf he
    have hp (i : ℕ) (hi : i ∈ I) : 0 < X.weight (W.peaks i) := by
      rw [hw i hi]
      exact (hf i hi).1
    obtain ⟨j,hj⟩ := hI
    have hc := (mul_nonneg (hf j hj).1.le (g.read_nonneg hav.subset (W.cuts j))).trans
      ((hf j hj).2.2 _ le_rfl (g.cuts_mono (Nat.le_succ j)
        ((Finset.mem_Ico.mp (hs hj)).2.trans_le hav.ends))).2
    have he' : 0 ≤ E := le_trans (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hf i hi).1.le (add_nonneg (g.read_nonneg hav.subset _)
        (g.read_nonneg hav.subset _))) he
    refine le_trans (le_of_eq ?_) (h D a b hav X I ⟨j,hj⟩ hs hp C E hc he' hx hfee)
    exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]
  intro D a b hav weight C E hf he
  obtain ⟨X,hx,hfee,hw⟩ := whole_scaling g hav
    ((g.cuts_mono hav.ends le_rfl).trans hn) weight hf he
  have hp (i : ℕ) (hi : i ∈ Finset.Ico a b) : 0 < X.weight (W.peaks i) := by
    rw [hw i hi]
    exact hf.1
  have hc := (mul_nonneg hf.1.le (g.read_nonneg hav.subset (W.cuts a))).trans
    (hf.2.2 _ le_rfl (g.cuts_mono hav.ordered.le hav.ends)).2
  have he' := (mul_nonneg hf.1.le (add_nonneg (g.read_nonneg hav.subset _)
    (g.read_nonneg hav.subset _))).trans he
  have hi : (Finset.Ico a b).Nonempty := ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,hav.ordered⟩⟩
  refine le_trans (le_of_eq ?_) (h D a b hav X _ hi (Finset.Subset.refl _) hp C E hc he' hx hfee)
  exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
