import Statements.TreePrice
import Proofs.Upper.RealPrice.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Finset Matrix

variable {d k l L B C D H M R E n p h : ℕ} {I J K O P N : Type}
  {S : Setup} {t : K → Term d I J} {c : K → Finset O}
  {A : K → O → Arc d → ℤ} {V : K → N → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {b θ : ℝ} {x : K → ℝ} {ρ : O → ℝ} {f : K → List (Arc d)}

def joint [DecidableEq K] (z : Finset O) (A : K → O → Arc d → ℤ) (V : K → N → Arc d → ℤ)
    (a : K) : (↥z ⊕ K × N) → Arc d → ℤ :=
  Sum.elim (fun i => A a i.val) fun i => if i.1 = a then V a i.2 else fun _ => 0


variable [Fintype I] [Fintype O] [Fintype N] [Fintype P] [Fintype K]
  [DecidableEq K] {z : Finset O} {a : K}

omit [Fintype O] [Fintype N] in
theorem joint_zero (hz : ∀ a, c a ⊆ z)
    (ho : ∀ a, ∀ i ∉ c a, A a i = fun _ => 0)
    (hf : observe (joint z A V) f = 0) :
    observe A f = 0 ∧ ∀ a i, reading (V a i) (f a) = 0 := by
  constructor
  · ext i
    by_cases hi : i ∈ z
    · exact congrFun hf (.inl ⟨i,hi⟩)
    · exact sum_eq_zero fun a _ => by
        rw [ho a i (fun h => hi (hz a h)),reading_zero]
  · intro a i
    have e := congrFun hf (.inr (a,i))
    rw [observe,sum_eq_single a] at e
    · simpa [joint] using e
    · intro a' _ h
      simp [joint,Ne.symm h]
    · simp

omit [Fintype K] in
theorem LocalRows.joint_limited
    (h : LocalRows S (t a) (c a) (A a) (V a) (U a) ρ b θ p M R) (z : Finset O) :
    Limited (t a).query.graph (joint z A V a) S.input := by
  rintro (i|⟨a',i⟩) e he
  · exact h.shared i e he
  · by_cases eq : a' = a
    · simpa [joint,eq] using h.privateRows i e he
    · simp [joint,eq]

theorem LocalRows.joint_bound
    (h : LocalRows S (t a) (c a) (A a) (V a) (U a) ρ b θ p M R) (z : Finset O)
    (e : Arc d) (he : e ∈ (t a).query.graph) :
    normI (fun i => joint z A V a i e) ≤ S.coeff := by
  refine le_trans ?_ (h.bound e he)
  simp only [normI,Fintype.sum_sum_type,Fintype.sum_prod_type,joint,Sum.elim_inl,
    Sum.elim_inr,ite_apply]
  apply Nat.add_le_add
  · rw [← sum_subtype z (fun _ => Iff.rfl) (fun i => (A a i e).natAbs)]
    exact sum_le_sum_of_subset (subset_univ _)
  · simp [apply_ite Int.natAbs]

end VASS.Ordinary.Travel.Pricing.Shorten
