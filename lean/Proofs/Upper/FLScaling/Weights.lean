import Statements.FLScaling
import Proofs.Upper.OmitTests.Mass

/-! The fixed timeline and the list of rescaled pieces give
the same sum. On a shared edge the stocks agree. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.Scaling

open Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {n d i j t : ℕ} {X : Scaling n}

theorem mem_steps : t ∈ X.steps i ↔ X.left i ≤ t ∧ t < X.right i := Finset.mem_Ico

theorem left_mem (X : Scaling n) (hi : i ∈ X.parts) : X.left i ∈ X.steps i :=
  mem_steps.mpr ⟨le_rfl,X.proper i hi⟩

theorem unique (X : Scaling n) (hi : i ∈ X.parts) (hj : j ∈ X.parts)
    (ht : t ∈ X.steps i) (ht' : t ∈ X.steps j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (X.disjoint i hi j hj hne) ht ht'

theorem weight_eq (X : Scaling n) (hi : i ∈ X.parts) (ht : t ∈ X.steps i) : X.weight t = X.factor i := by
  unfold weight
  rw [Finset.sum_eq_single i]
  · simp [ht]
  · intro j hj hji
    have h : t ∉ X.steps j := fun ht' => hji (X.unique hj hi ht' ht)
    simp [h]
  · exact fun h => False.elim (h hi)

theorem weight_zero (X : Scaling n) (h : ∀ i ∈ X.parts, t ∉ X.steps i) : X.weight t = 0 := by
  exact Finset.sum_eq_zero fun i hi => if_neg (h i hi)

theorem weight_outside (X : Scaling n) (h : n ≤ t) : X.weight t = 0 := by
  exact X.weight_zero fun i hi ht => (not_lt_of_ge ((X.ends i hi).trans h)) (mem_steps.mp ht).2

theorem shared_last (X : Scaling n) (h : 0 < n) : ¬ X.shared (n-1) := by
  rintro ⟨i,hi,_,ht⟩
  have he := (mem_steps.mp ht).2.trans_le (X.ends i hi)
  omega

theorem weighted_sum (X : Scaling n) (f : ℕ → ℝ) :
    (∑ t ∈ Finset.range n, X.weight t * f t) =
      ∑ i ∈ X.parts, X.factor i * (∑ t ∈ X.steps i, f t) := by
  simp only [weight,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun ht => ⟨(mem_steps.mp ht).2.trans_le (X.ends i hi),ht⟩⟩

theorem shared_stock (X : Scaling n) (D : Finset (Fin d)) (S : ℕ → Stock d) (h : X.shared t) :
    X.output D S t = X.input D S (t+1) := by
  obtain ⟨i,hi,h₁,h₂⟩ := h
  unfold input output
  rw [X.weight_eq hi h₁,X.weight_eq hi h₂]

private theorem mass_masked (D : Finset (Fin d)) (s : Stock d) (a : ℝ) :
    mass Finset.univ (fun j => if j ∈ D then a*s j else 0) = a*mass D s := by
  unfold mass
  rw [← Finset.sum_filter,Finset.mul_sum]
  congr 1
  ext j
  simp

theorem input_mass (X : Scaling n) (D : Finset (Fin d)) (S : ℕ → Stock d)
    (t : ℕ) : mass Finset.univ (X.input D S t) = X.weight t * mass D (S t) :=
  mass_masked D _ _

theorem output_mass (X : Scaling n) (D : Finset (Fin d)) (S : ℕ → Stock d)
    (t : ℕ) : mass Finset.univ (X.output D S t) = X.weight t * mass D (S (t+1)) :=
  mass_masked D _ _

theorem Placement.weight_le {W : Stretches d} {D : Finset (Fin d)} {a b : ℕ} {C : ℝ}
    (h : X.Placement W D a b C) (hs : 0 < W.scale) :
    0 ≤ X.weight t ∧ X.weight t ≤ 1/W.scale := by
  classical
  by_cases ht : ∃ i ∈ X.parts, t ∈ X.steps i
  · obtain ⟨i,hi,ht⟩ := ht
    rw [X.weight_eq hi ht]
    exact ⟨X.nonneg i hi,(h.fits i hi).2.1⟩
  have hzero := X.weight_zero fun i hi ht' => ht ⟨i,hi,ht'⟩
  rw [hzero]
  exact ⟨le_rfl,div_nonneg zero_le_one hs.le⟩

theorem Placement.pos_inside {W : Stretches d} {D : Finset (Fin d)} {a b : ℕ} {C : ℝ}
    (h : X.Placement W D a b C) (ht : 0 < X.weight t) :
    W.cuts a ≤ t ∧ t+1 ≤ W.cuts b := by
  have ht' : ∃ i ∈ X.parts, t ∈ X.steps i := by
    by_contra he
    exact ht.ne' (X.weight_zero fun i hi ht' => he ⟨i,hi,ht'⟩)
  obtain ⟨i,hi,hi'⟩ := ht'
  exact ⟨(h.inside i hi).1.trans (mem_steps.mp hi').1,
    (mem_steps.mp hi').2.trans_le (h.inside i hi).2⟩

end VASS.Ordinary.Raw.Terminal.Redemption.FL.Scaling
