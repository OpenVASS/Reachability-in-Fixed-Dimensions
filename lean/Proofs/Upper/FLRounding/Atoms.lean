import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! FL Section 3.2. A single shift suffices for every coordinate at
every time. Only finitely many thresholds affect the rounding, so
the average is a finite weighted sum. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

/-- The measure of each lower interval with a prescribed endpoint,
represented by finitely many atoms. -/
theorem finite_thresholds (s : Finset ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ a ∈ s, 0 ≤ a ∧ a ≤ b) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w u : Ω → ℝ),
      0 ≤ w ∧ (∑ i, w i) = b ∧ (∀ i, w i ≠ 0 → u i < b) ∧
      ∀ a ∈ s, (∑ i, if u i < a then w i else 0) = a := by
  induction s using Finset.induction_on_max generalizing b with
  | h0 =>
    refine ⟨Unit, inferInstance, fun _ => b, fun _ => 0, fun _ => hb, ?_, ?_, ?_⟩
    · simp
    · exact fun _ h => lt_of_le_of_ne hb (Ne.symm h)
    · simp
  | step a s ha ih =>
    obtain ⟨ha₀, hab⟩ := hs a (Finset.mem_insert_self _ _)
    obtain ⟨Ω, fΩ, w, u, hw, he, hu, hr⟩ := ih a ha₀ (fun x hx =>
      ⟨(hs x (Finset.mem_insert_of_mem hx)).1, (ha x hx).le⟩)
    let w' : Option Ω → ℝ := fun i => i.elim (b - a) w
    let u' : Option Ω → ℝ := fun i => i.elim a u
    refine ⟨Option Ω, inferInstance, w', u', ?_, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · exact sub_nonneg.mpr hab
      · exact hw i
    · rw [Fintype.sum_option]
      change b - a + (∑ i, w i) = b
      rw [he, sub_add_cancel]
    · rintro (_ | i) h
      · exact lt_of_le_of_ne hab (fun e => h (sub_eq_zero.mpr e.symm))
      · exact (hu i h).trans_le hab
    · intro x hx
      rw [Fintype.sum_option]
      change (if a < x then b - a else 0) + (∑ i, if u i < x then w i else 0) = x
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [if_neg (lt_irrefl _), zero_add]
        refine Eq.trans ?_ he
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : w i = 0
        · simp [hi]
        · exact if_pos (hu i hi)
      · rw [if_neg (not_lt.mpr (ha x hx).le), zero_add, hr x hx]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
