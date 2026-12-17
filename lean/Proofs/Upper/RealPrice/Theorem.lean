import Proofs.Upper.RealPrice.Signs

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


variable [Fintype K] [Fintype I] [Fintype O] [Fintype P]

theorem Estimate.zero (t : K → Term d I J) (A : K → O → Arc d → ℤ)
    (U : K → P → Arc d → ℤ) (C E : ℕ) (θ : ℝ) : Estimate t A U C E θ 0 := by
  simp [Estimate,imbalance,Linear.evaluate_zero]

theorem Estimate.combine {y : K → ℝ} {r : ℝ} (hx : Estimate t A U C E θ x)
    (hy : Estimate t A U C E θ y) (hr : 0 ≤ r)
    (he : imbalance (column t A) (r • x + y) =
      r * imbalance (column t A) x + imbalance (column t A) y) :
    Estimate t A U C E θ (r • x + y) := by
  unfold Estimate at *
  rw [he]
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hx hr,hy]

theorem real_price : RealPrice := by
  intro d I J K O P iK iI iJ iO iP S t A U b θ E M D R x h hb hd hx
  obtain ⟨G,ho,hg⟩ := Rays.choose_signs (column t A) x
  have hf : Linear.Fits (M*S.input+1) (column t A) := by
    intro i a
    have hu := reading_bound (h.ready a).1.allowed.1.trace.subset (h.limited a) i
    exact hu.trans ((Nat.mul_le_mul_right _ (h.small a).1).trans (Nat.le_succ _))
  have hc := Linear.natural_weak (Nat.succ_pos _) (ho.bounded hf) hx hg
  suffices (∀ i, 0 ≤ Linear.evaluate (G i) x) ∧ Estimate t A U S.coeff E θ x from this.2
  apply hc.induction (Q := fun y => (∀ i, 0 ≤ Linear.evaluate (G i) y) ∧
    Estimate t A U S.coeff E θ y)
  · exact ⟨fun _ => (Linear.evaluate_zero _).ge,Estimate.zero ..⟩
  rintro _ y r ⟨m,hm,hs,rfl⟩ ⟨hy,hy'⟩ hr
  have hi (i) : 0 ≤ Linear.evaluate (G i) (Rays.realCount m) := by
    rw [Rays.eval_read]
    exact_mod_cast hs i
  obtain ⟨he,ha⟩ := ho.combine hi hy hr
  exact ⟨he,(Rays.natural h hb hd hm).combine hy' hr ha⟩

end VASS.Ordinary.Travel.Pricing.Shorten
