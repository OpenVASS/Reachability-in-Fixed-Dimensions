import Statements.PaidDeletion
import Proofs.Upper.WholeDeletion.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}

variable [Fintype O]

@[simp] theorem normI_zero : normI (0 : O → ℤ) = 0 := normI_eq_zero.mpr rfl

theorem normI_add (x y : O → ℤ) : normI (x+y) ≤ normI x + normI y := by
  rw [normI,normI,normI,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Int.natAbs_add_le ..

@[simp] theorem normI_neg (x : O → ℤ) : normI (-x) = normI x := by
  simp [normI]

theorem normI_sub (x y : O → ℤ) : normI (x-y) ≤ normI x + normI y := by
  rw [sub_eq_add_neg]
  exact (normI_add _ _).trans (le_of_eq (by rw [normI_neg]))

theorem normI_scale (x : O → ℤ) (q : ℕ) :
    normI (fun i => (q:ℤ)*x i) = q * normI x := by
  simp [normI,Int.natAbs_mul,Finset.mul_sum]

theorem normI_sum (f : K → O → ℤ) (s : Finset K) :
    normI (fun i => ∑ a ∈ s, f a i) ≤ ∑ a ∈ s, normI (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normI]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (normI_add (f a) (fun i => ∑ b ∈ s, f b i)).trans (Nat.add_le_add_left ih _)

theorem rowsBound.one (h : rowsBound Q A C) (a : K) (v : List (Arc d))
    (hv : v ⊆ (Q a).graph) : normI (fun i => reading (A a i) v) ≤ C*v.length := by
  induction v with
  | nil => simp [normI]
  | cons x v ih =>
    obtain ⟨hx,hv⟩ := List.cons_subset.mp hv
    simp only [reading_cons,List.length_cons,Nat.mul_succ,Nat.add_comm _ C]
    exact (normI_add (fun i => A a i x) (fun i => reading (A a i) v)).trans
      (Nat.add_le_add (h _ _ hx) (ih hv))

variable [Fintype K]

theorem rowsBound.localSize_le (h : rowsBound Q A C) (hf : fits Q f) :
    localSize A f ≤ C*lengthSum f := by
  rw [lengthSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => h.one a _ (hf a)

theorem rowsBound.observe_le (h : rowsBound Q A C) (hf : fits Q f) :
    normI (observe A f) ≤ C*lengthSum f :=
  (normI_sum (fun a i => reading (A a i) (f a)) Finset.univ).trans (h.localSize_le hf)

end VASS.Ordinary.Travel.Pricing.Shorten
