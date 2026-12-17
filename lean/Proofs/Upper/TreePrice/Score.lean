import Proofs.Upper.TreePrice.Bounded
import Proofs.Upper.TreeSparsity.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Finset Matrix

variable {d k l L B C D H M R E n p h : ℕ} {I J K O P N : Type}
  {S : Setup} {t : K → Term d I J} {c : K → Finset O}
  {A : K → O → Arc d → ℤ} {V : K → N → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {b θ : ℝ} {x : K → ℝ} {ρ : O → ℝ} {f : K → List (Arc d)}

open Linear.Tree

noncomputable def values (t : K → Term d I J) (A : K → O → Arc d → ℤ) (a : K) (i : O) :
    ℝ := column t A i a

theorem balance_eq [Fintype K] (t : K → Term d I J) (A : K → O → Arc d → ℤ)
    (x : K → ℝ) (i : O) :
    balance (values t A) univ x i = Linear.evaluate (column t A i) x :=
  sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype I] [Fintype O] [Fintype N] [Fintype P]

noncomputable def difference (t : K → Term d I J) (V : K → N → Arc d → ℤ)
    (U : K → P → Arc d → ℤ) (C E : ℕ) (θ : ℝ) (a : K) :=
  E * θ * deviations t U a - 2 * (E * costs t a +
    θ * priceWeight C * (E * deviations t V a + lengths t a))

theorem estimate_iff [Fintype K] [DecidableEq O] :
    TreeEstimate t A V U C E θ x ↔
      score (values t A) (difference t V U C E θ) (2*θ*priceWeight C*E) ∅ univ x ≤ 0 := by
  simp only [TreeEstimate,score,sdiff_empty,balance_eq,imbalance,dotProduct]
  have he : (∑ a, x a * difference t V U C E θ a) =
      E*θ*(∑ a, x a * deviations t U a) -
      2*(E*(∑ a, x a * costs t a)+θ*priceWeight C*(E*(∑ a, x a * deviations t V a) +
      ∑ a, x a * lengths t a)) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by unfold difference; ring
  rw [he]
  constructor <;> intro h <;> linarith only [h]

omit [Fintype I] [Fintype P] [Fintype N] in
theorem score_subtype [DecidableEq O] (v : K → O → ℝ) (w : K → ℝ) (r : ℝ)
    (s : Finset K) (x : K → ℝ) :
    score v w r ∅ s x =
      score (fun a : ↥s => v a.val) (fun a => w a.val) r ∅ univ (fun a => x a.val) := by
  simp only [score,balance]
  rw [sum_subtype s (fun _ => Iff.rfl)]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [sum_subtype s (fun _ => Iff.rfl)]

end VASS.Ordinary.Travel.Pricing.Shorten
