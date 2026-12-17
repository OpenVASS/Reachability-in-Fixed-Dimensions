import Statements.Band
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Push

/-! A gap among at most d maxima. We test directly for the existence
of a hit, so a maximum over an empty segment needs no convention. -/

namespace VASS.Scan

theorem width_pos (d n : ℕ) : 0 < width d n := Nat.pow_pos (by omega)

theorem width_mono (d : ℕ) {n m : ℕ} (h : n ≤ m) : width d n ≤ width d m :=
  Nat.pow_le_pow_right (by omega) h

theorem width_step (d n : ℕ) : (d+1)*(width d n+1) ≤ width d (n+1) := by
  have h : width d n+1 ≤ 2*width d n := by have := width_pos d n;omega
  apply (Nat.mul_le_mul_left (d+1) h).trans
  rw [← Nat.mul_assoc]
  unfold width
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

variable {I : Type} [Fintype I]

theorem gap {R : ℕ → ℕ} (hr : Monotone R) (z : List (Mark I)) (l stride : ℕ) :
    ∃ k ≤ Fintype.card I, ∀ i,
      (∀ x ∈ z, x i ≤ R (l+k*stride)) ∨ (∃ x ∈ z, R (l+(k+1)*stride) ≤ x i) := by
  classical
  by_contra h
  push Not at h
  let K := Fin (Fintype.card I + 1)
  have g : ∀ k : K, ∃ i, (∃ x ∈ z, R (l+k.val*stride) < x i) ∧
      ∀ x ∈ z, x i < R (l+(k.val+1)*stride) := fun k => h k.val (by omega)
  choose f hf using g
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [show Fintype.card K = Fintype.card I + 1 from Fintype.card_fin _]
    exact Nat.lt_succ_self _)
  have e : ∀ i j : K, i.val < j.val → f i ≠ f j := by
    intro i j hlt hfe
    obtain ⟨x,hx,hx'⟩ := (hf j).1
    have hx₁ := (hf i).2 x hx
    rw [hfe] at hx₁
    have h₀ := hr (Nat.add_le_add_left (Nat.mul_le_mul_right stride hlt) l)
    exact (not_lt_of_ge h₀) (hx'.trans hx₁)
  exact hij (Fin.ext (le_antisymm (Nat.le_of_not_gt (fun g => e j i g he.symm))
    (Nat.le_of_not_gt (fun g => e i j g he))))

theorem gap_step {R : ℕ → ℕ} (hr : Monotone R) (z : List (Mark I)) {l u n : ℕ}
    (h : l + width (Fintype.card I) (n+1) ≤ u) :
    ∃ a b, l ≤ a ∧ a+1+width (Fintype.card I) n ≤ b ∧ b ≤ u ∧
      ∀ i, (∀ x ∈ z, x i ≤ R a) ∨ (∃ x ∈ z, R b ≤ x i) := by
  let step := width (Fintype.card I) n+1
  obtain ⟨k,hk,e⟩ := gap hr z l step
  refine ⟨l+k*step,l+(k+1)*step,Nat.le_add_right ..,?_,?_,e⟩
  · rw [Nat.succ_mul]
    unfold step
    omega
  · exact (Nat.add_le_add_left ((Nat.mul_le_mul_right step
      (Nat.succ_le_succ hk)).trans (width_step ..)) l).trans h

end VASS.Scan
