import Statements.Propagation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Nonnegative real combinations at a single time, and elimination
of entire times in an untested return list. A selected time keeps
its place and one coefficient scales all its components. -/

namespace VASS.Linear

open Ordered Finset

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def Conic (P : E → Prop) (x : E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → E) (a : I → ℝ),
    (∀ i, P (v i)) ∧ (∀ i, 0 ≤ a i) ∧ ∑ i, a i • v i = x

def FewTerms : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (P : E → Prop) (x : E), Conic P x →
    ∃ n ≤ Module.finrank ℝ E, ∃ (v : Fin n → E) (a : Fin n → ℝ),
      (∀ i, P (v i)) ∧ (∀ i, 0 ≤ a i) ∧ ∑ i, a i • v i = x

namespace Selection

def variation {d : ℕ} (v : Stock d) : Stock d := fun i => |v i|

def Untested : Prop :=
  ∀ {d : ℕ} {I : Type} (s : Finset I) (v : I → Stock d),
    ∃ (t : Finset I) (a : I → ℝ), t ⊆ s ∧ t.card ≤ 2*d ∧
      (∀ i ∈ t, 0 ≤ a i) ∧
      ∑ i ∈ t, a i • v i = ∑ i ∈ s, v i ∧
      ∑ i ∈ t, variation (a i • v i) = ∑ i ∈ s, variation (v i)

end Selection
end VASS.Linear
