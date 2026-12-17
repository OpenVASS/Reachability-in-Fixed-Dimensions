import Proofs.Upper.DeletionRun.Scale

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}
variable {n : ℕ}

variable [Fintype K] [Fintype I]

theorem Held.amplify (h : Held S t b T E D m e) (hn : 1 ≤ n)
    (hm : ∀ a, n * m a ≤ D) :
    Held S t b (n*T) E D (references n m) (amplify n e) := by
  refine ⟨fun a => ⟨Nat.mul_pos hn (h.count a).1,hm a⟩,fun a => ?_,?_⟩
  · rw [stage_amplify]
    exact (h.safe a).multiply hn
  · rw [gain_amplify,size_amplify,Nat.cast_mul,mul_left_comm b,← mul_add]
    exact mul_le_mul_of_nonneg_left h.total (Nat.cast_nonneg n)

structure Progress [Fintype O] [Fintype P] (S : Setup) (t : K → Term d I J)
    (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (b θ T : ℝ) (E D : ℕ) (m : K → ℕ) (e : K → Holding d) (n : ℕ)
    (y : K → Holding d) : Prop where
  held : Held S t b (n*T) E D (references n m) y
  cost : gain t (references n m) y ≤ n * gain t m e
  budget : potential t A U S.coeff θ (references n m) y ≤ n * potential t A U S.coeff θ m e

variable [Fintype O] [Fintype P]

theorem Progress.start (h : Held S t b T E D m e) :
    Progress S t A U b θ T E D m e 1 e := by
  constructor <;> simp [h]

theorem Progress.amplify (h : Progress S t A U b θ T E D m e n y)
    (hq : 1 ≤ q) (hm : ∀ a, q*n*m a ≤ D) :
    Progress S t A U b θ T E D m e (q*n) (amplify q y) := by
  constructor
  · rw [Nat.cast_mul,mul_assoc,references_mul]
    exact h.held.amplify hq (fun a => by rw [references,← Nat.mul_assoc];exact hm a)
  · rw [references_mul,gain_amplify,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.cost (Nat.cast_nonneg q)
  · rw [references_mul,potential_amplify,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.budget (Nat.cast_nonneg q)

end VASS.Ordinary.Travel.Pricing.Shorten
