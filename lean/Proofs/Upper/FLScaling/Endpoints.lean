import Proofs.Upper.FLScaling.Weights
import Mathlib.Algebra.BigOperators.Intervals

/-! On the fixed timeline, external input and output occur
exactly at the ends of the selected pieces. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL.Scaling

open Linear Linear.Ordered Linear.Ledger Linear.Selection
open scoped Classical

variable {n d i t : ℕ} {X : Scaling n}

private def exteriorIn (X : Scaling n) (t : ℕ) := t=0 ∨ ¬ X.shared (t-1)

private theorem entrance (hi : i ∈ X.parts) (ht : t ∈ X.steps i) :
    X.exteriorIn t ↔ t = X.left i := by
  have ht' := mem_steps.mp ht
  constructor
  · rintro (rfl|h)
    · omega
    by_contra hne
    apply h
    exact ⟨i,hi,mem_steps.mpr (by omega),mem_steps.mpr (by omega)⟩
  · intro he
    by_cases hz : t=0
    · exact Or.inl hz
    right
    rintro ⟨j,hj,h₁,h₂⟩
    have h₂' : t ∈ X.steps j := by
      have hh := mem_steps.mp h₂
      exact mem_steps.mpr (by omega)
    obtain rfl := X.unique hi hj ht h₂'
    have hh := mem_steps.mp h₁
    omega

private theorem departure (hi : i ∈ X.parts) (ht : t ∈ X.steps i) :
    (¬ X.shared t) ↔ t+1 = X.right i := by
  have ht' := mem_steps.mp ht
  constructor
  · intro h
    by_contra hne
    exact h ⟨i,hi,ht,mem_steps.mpr (by omega)⟩
  · intro he
    rintro ⟨j,hj,h₁,h₂⟩
    obtain rfl := X.unique hi hj ht h₁
    exact (not_lt_of_ge he.ge) (mem_steps.mp h₂).2

private theorem piece_boundary (X : Scaling n) (hi : i ∈ X.parts) (f : ℕ → ℝ) :
    (∑ t ∈ X.steps i, ((if X.exteriorIn t then f t else 0) +
      (if ¬ X.shared t then f (t+1) else 0))) = f (X.left i)+f (X.right i) := by
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (X.left i)]
    · simp only [if_pos ((entrance hi (X.left_mem hi)).mpr rfl)]
    · intro t ht hne
      exact if_neg (fun h => hne ((entrance hi ht).mp h))
    · exact fun h => False.elim (h (X.left_mem hi))
  · have hp := X.proper i hi
    have ht : X.right i-1 ∈ X.steps i := mem_steps.mpr (by omega)
    have ht' : X.right i-1+1 = X.right i := by omega
    rw [Finset.sum_eq_single (X.right i-1)]
    · rw [if_pos ((departure hi ht).mpr ht'),ht']
    · intro t ht hne
      exact if_neg (fun h => hne (by have := (departure hi ht).mp h; omega))
    · exact fun h => False.elim (h ht)

noncomputable def boundary (X : Scaling n) (f g : ℕ → ℝ) :=
  f 0 + g (n-1) + ∑ t ∈ Finset.range (n-1), if X.shared t then 0 else g t+f (t+1)

private theorem boundary_as_sum (X : Scaling n) (f g : ℕ → ℝ)
    (h0 : n=0 → f 0 = 0 ∧ g 0 = 0) :
    X.boundary f g = ∑ t ∈ Finset.range n,
      ((if X.exteriorIn t then f t else 0) + (if ¬ X.shared t then g t else 0)) := by
  cases n with
  | zero => simp [boundary,(h0 rfl).1,(h0 rfl).2]
  | succ n =>
    let enter := fun t => if X.exteriorIn t then f t else 0
    let exit := fun t => if ¬ X.shared t then g t else 0
    have he : enter 0 = f 0 := by simp [enter,exteriorIn]
    have hx : exit n = g n := by
      have ht : ¬ X.shared n := X.shared_last (Nat.succ_pos n)
      simp [exit,ht]
    change X.boundary f g = ∑ t ∈ Finset.range (n+1), (enter t + exit t)
    rw [Finset.sum_add_distrib,Finset.sum_range_succ' enter n,Finset.sum_range_succ exit n,
      he,hx,boundary,Nat.add_sub_cancel]
    have hsum : (∑ t ∈ Finset.range n, if X.shared t then 0 else g t+f (t+1)) =
        (∑ t ∈ Finset.range n, enter (t+1)) + ∑ t ∈ Finset.range n, exit t := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : X.shared t <;> simp [enter,exit,exteriorIn,ht,add_comm]
    rw [hsum]
    ac_rfl

noncomputable def endpointFee (X : Scaling n) (D : Finset (Fin d)) (S : ℕ → Stock d) :=
  X.boundary (fun t => mass Finset.univ (X.input D S t))
    (fun t => mass Finset.univ (X.output D S t))

theorem endpointFee_eq (X : Scaling n) (D : Finset (Fin d)) (S : ℕ → Stock d) :
    X.endpointFee D S = ∑ i ∈ X.parts,
      X.factor i * (mass D (S (X.left i))+mass D (S (X.right i))) := by
  unfold endpointFee
  simp only [input_mass,output_mass]
  rw [X.boundary_as_sum _ _ (fun h => by simp [X.weight_outside (t:=0) h.le])]
  have he := X.weighted_sum (fun t =>
    (if X.exteriorIn t then mass D (S t) else 0) +
      (if ¬ X.shared t then mass D (S (t+1)) else 0))
  simp only [mul_add,mul_ite,mul_zero] at he
  rw [he]
  exact Finset.sum_congr rfl fun i hi => by rw [X.piece_boundary hi]

end VASS.Ordinary.Raw.Terminal.Redemption.FL.Scaling
