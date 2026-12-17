import Proofs.Upper.RealPrice.Linear

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}
variable {n : ℕ}
variable {x : K → ℝ}

namespace Rays

open Linear

variable [Fintype K] {H G : O → K → ℤ} {y' : K → ℝ} {r : ℝ}

theorem evaluate_neg (a : K → ℤ) (x : K → ℝ) :
    evaluate (-a) x = -evaluate a x := by
  simp [evaluate,Finset.sum_neg_distrib]

def Orients (H G : O → K → ℤ) := ∀ i, G i = H i ∨ G i = - H i

theorem choose_signs (H : O → K → ℤ) (x : K → ℝ) :
    ∃ G, Orients H G ∧ ∀ i, 0 ≤ evaluate (G i) x := by
  refine ⟨fun i => if 0 ≤ evaluate (H i) x then H i else -H i,fun i => ?_,fun i => ?_⟩
  · dsimp only
    split <;> simp
  · dsimp only
    split
    · assumption
    · rw [evaluate_neg]; linarith

omit [Fintype K] in
theorem Orients.bounded (h : Orients H G) (hb : Fits M H) : Fits M G := by
  intro i a
  rcases h i with e|e <;> simpa [e] using hb i a

theorem Orients.exact [Fintype O] (h : Orients H G) (hx : ∀ i, 0 ≤ evaluate (G i) x) :
    imbalance H x = ∑ i, evaluate (G i) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← abs_of_nonneg (hx i)]
  rcases h i with he|he
  · rw [he]
  · rw [he,evaluate_neg,abs_neg]

theorem Orients.combine [Fintype O] (h : Orients H G) (hx : ∀ i, 0 ≤ evaluate (G i) x)
    (hy : ∀ i, 0 ≤ evaluate (G i) y') (hr : 0 ≤ r) :
    (∀ i, 0 ≤ evaluate (G i) (r • x + y')) ∧
      imbalance H (r • x + y') = r * imbalance H x + imbalance H y' := by
  have he (i) : 0 ≤ evaluate (G i) (r • x + y') := by
    rw [evaluate_add,evaluate_smul]
    exact add_nonneg (mul_nonneg hr (hx i)) (hy i)
  refine ⟨he,?_⟩
  rw [h.exact he,h.exact hx,h.exact hy]
  simp only [evaluate_add,evaluate_smul,Finset.sum_add_distrib,Finset.mul_sum]

theorem eval_read (a : K → ℤ) (m : K → ℕ) : evaluate a (realCount m) = (read a m:ℝ) := by
  simp [evaluate,realCount,Linear.read]

end Rays

end VASS.Ordinary.Travel.Pricing.Shorten
