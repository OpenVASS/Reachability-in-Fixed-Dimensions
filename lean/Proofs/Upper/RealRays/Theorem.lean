import Proofs.Upper.RealRays.Peel

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {B M : ℕ}
    {x y : I → ℝ} {v : I → ℕ} {s : Finset I} {i : I} {r : ℝ}

theorem Conic.induction {E : Type} [AddCommGroup E] [Module ℝ E] {P Q : E → Prop} {x : E}
    (h : Conic P x) (h₀ : Q 0)
    (h₁ : ∀ v y, ∀ r : ℝ, P v → Q y → 0 ≤ r → Q (r • v + y)) : Q x := by
  classical
  obtain ⟨I,fi,v,a,hv,ha,rfl⟩ := h
  suffices ∀ s : Finset I, Q (∑ i ∈ s, a i • v i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact h₁ _ _ _ (hv i) ih (ha i)

theorem real_rays : RealRays := by
  intro I J fi fj A x M hf B
  refine ⟨fun h => h.generate hf (s := Finset.univ) (fun _ _ => Finset.mem_univ _),?_⟩
  intro h
  apply h.induction (Q := RealKernel A) ⟨fun _ => le_rfl,fun _ => evaluate_zero _⟩
  rintro _ y r ⟨v,hv,_,_,rfl⟩ hy hr
  exact (hv.real.scale hr).add hy

end VASS.Linear
