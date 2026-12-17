import Statements.ConstantPrice
import Proofs.Upper.PriceFrame.Theorem
import Proofs.Upper.TreePrice.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k : ℕ} {I J K O : Type}
  {S : Setup} {t : K → Term d I J} {F U : K → Frame I}
  {c : K → Finset O} {T : K → O → I → ℤ} {ρ q : O → ℝ} {x : K → ℝ}
  {θ b : ℝ} {a : K} {w : List (Arc d)}

variable [Fintype I] [Fintype O]

def pull (T : O → I → ℤ) (q : O → ℝ) (i : I) := evaluate (fun j => T j i) q

omit [Fintype O] in
theorem int_cast (T : O → I → ℤ) (v : I → ℤ) (i : O) :
    (applyInt T v i : ℝ) = evaluate (T i) (liftVec v) :=
  (Frame.dot_lift _ _).symm

theorem pull_identity (T : O → I → ℤ) (q : O → ℝ) (x : I → ℝ) :
    (pull T q) ⬝ᵥ x = ∑ i, q i * evaluate (T i) x :=
  (Tree.interchange T q x).symm

theorem pull_apply (T : O → I → ℤ) (q : O → ℝ) (v : I → ℤ) :
    evaluate v (pull T q) = evaluate (applyInt T v) q := by
  change liftVec v ⬝ᵥ pull T q = _
  rw [dotProduct_comm,pull_identity]
  exact sum_congr rfl fun i _ => by rw [int_cast,mul_comm]

theorem orthogonal_iff {t : Term d I J} {F : Frame I} {T : O → I → ℤ} :
    F.annihilates (t.price - pull T ρ) ↔ Agree t F T ρ := by
  simp only [Frame.annihilates,Agree,evaluate_sub,pull_apply,sub_eq_zero]

theorem Agree.all {t : Term d I J} {F : Frame I} {T : O → I → ℤ} {v : I → ℤ}
    (h : Agree t F T ρ) (hf : F.Valid B) (hv : F.contains v) :
    evaluate v t.price = evaluate (applyInt T v) ρ := by
  have he := hf.orthogonal (orthogonal_iff.mpr h) hv
  rwa [evaluate_sub,pull_apply,sub_eq_zero] at he

theorem Agree.smaller {t : Term d I J} {F U : Frame I} {T : O → I → ℤ}
    (h : Agree t F T ρ) (hf : F.Valid B) (hu : U.smaller F) :
    Agree t U T ρ := fun i => h.all hf (hu i)

omit [Fintype I] in
theorem zero_pull (T : O → I → ℤ) : pull T 0 = 0 :=
  funext fun _ => evaluate_zero _

end VASS.Ordinary.Travel.Pricing
