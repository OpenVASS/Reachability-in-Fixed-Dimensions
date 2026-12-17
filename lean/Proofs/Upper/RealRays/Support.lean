import Statements.RealRays
import Proofs.Upper.Dual.Bound
import Proofs.Upper.Linear.Coefficients
import Proofs.Upper.Conic.Basic

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {B M : ℕ}
    {x y : I → ℝ} {v : I → ℕ} {s : Finset I} {i : I} {r : ℝ}

/-- First secure the old zero coordinates using the strict alternative.
The bound comes from applying the integral ray lemma to the original
matrix, independently of the number of temporary coordinate equations. -/
theorem RealKernel.supported (h : RealKernel A x) (hf : Fits M A) (hi : 0 < x i) :
    ∃ v, Kernel A v ∧ Bounded (box (Fintype.card I) (Fintype.card J) M) v ∧
      (∃ j, 0 < v j) ∧ ∀ j, x j = 0 → v j = 0 := by
  classical
  let L : J ⊕ I → I → ℤ := Sum.elim A
    (fun j k => if x j = 0 then (if k = j then 1 else 0) else 0)
  let O : Unit → I → ℤ := fun _ j => if j = i then 1 else 0
  have hr : RealStrict L O x := by
    refine ⟨h.1,?_,?_⟩
    · rintro (j|j)
      · exact h.2 j
      by_cases h₀ : x j = 0 <;> simp [L,h₀,evaluate]
    intro u
    simpa [O,evaluate] using hi
  obtain ⟨w,hw,hp⟩ := hr.integral
  have hm : 0 < w i := by simpa [O,read] using hp ()
  have hz (j) (h₀ : x j = 0) : w j = 0 := by simpa [L,h₀,read] using hw (.inr j)
  obtain ⟨v,hv,hs,hb,hv'⟩ := hf.rays w (fun j => hw (.inl j)) ⟨_,hm⟩
  exact ⟨v,hv,hb,hv',fun j h₀ => hs j (hz j h₀)⟩

omit [Fintype J] in
theorem Kernel.real (h : Kernel A v) : RealKernel A (fun i => (v i : ℝ)) := by
  refine ⟨fun _ => Nat.cast_nonneg _,fun j => ?_⟩
  simpa [read,evaluate] using congrArg (Int.cast : ℤ → ℝ) (h j)

theorem evaluate_smul (a : I → ℤ) (r : ℝ) (x : I → ℝ) :
    evaluate a (r • x) = r * evaluate a x := by
  simp only [evaluate,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

omit [Fintype J] in
theorem RealKernel.scale (h : RealKernel A x) (hr : 0 ≤ r) : RealKernel A (r • x) := by
  exact ⟨fun i => mul_nonneg hr (h.1 i), fun j => by rw [evaluate_smul,h.2,mul_zero]⟩

omit [Fintype J] in
theorem RealKernel.add (h : RealKernel A x) (g : RealKernel A y) : RealKernel A (x+y) :=
  ⟨fun i => add_nonneg (h.1 i) (g.1 i),fun j => by rw [evaluate_add,h.2,g.2,add_zero]⟩

end VASS.Linear
