import Statements.DeletionRun
import Proofs.Upper.DeletionStages.Theorem
import Proofs.Upper.Normalization.Theorem

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}
variable {n : ℕ}

@[simp] theorem references_one (m : K → ℕ) : references 1 m = m := by
  funext a; simp [references]

@[simp] theorem references_mul (n q : ℕ) (m : K → ℕ) :
    references (n*q) m = references n (references q m) := by
  funext a; simp [references,Nat.mul_assoc]

@[simp] theorem words_amplify (n : ℕ) (e : K → Holding d) (a : K) :
    words (amplify n e) a = copies (words e a) n := Holding.multiply_inventory _ _

variable [Fintype K]

@[simp] theorem size_amplify (n : ℕ) (e : K → Holding d) :
    size (amplify n e) = n * size e := by
  simp only [size,lengthSum,words_amplify,copies_length,Finset.mul_sum]

@[simp] theorem stage_amplify (n : ℕ) (e : K → Holding d) : stage (amplify n e) = stage e := by
  simp only [stage,activeCount,amplify,Holding.multiply_active]

@[simp] theorem peaks_amplify (n : ℕ) (e : K → Holding d) : peaks (amplify n e) = peaks e := by
  simp only [peaks,peakCharge,amplify,Holding.multiply_peak]

@[simp] theorem target_amplify [Fintype O] (A : K → O → Arc d → ℤ) (n : ℕ)
    (e : K → Holding d) : target A (amplify n e) = n * target A e := by
  have he : observe A (words (amplify n e)) = fun i => (n:ℤ)*observe A (words e) i := by
    funext i
    simp only [observe,words_amplify,reading_copies,Finset.mul_sum]
  rw [target,target,he,normI_scale]

@[simp] theorem local_amplify [Fintype P] (U : K → P → Arc d → ℤ) (n : ℕ)
    (e : K → Holding d) : localSize U (words (amplify n e)) = n * localSize U (words e) := by
  simp only [localSize,words_amplify,reading_copies,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => normI_scale (fun i => reading (U a i) (words e a)) n

variable [Fintype I]

@[simp] theorem gain_amplify (t : K → Term d I J) (m : K → ℕ) (n : ℕ)
    (e : K → Holding d) :
    gain t (references n m) (amplify n e) = n * gain t m e := by
  simp only [gain,references,words_amplify,Term.gain_copies,Finset.mul_sum]

@[simp] theorem potential_amplify [Fintype O] [Fintype P] (t : K → Term d I J)
    (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (C : ℕ) (θ : ℝ) (m : K → ℕ) (n : ℕ) (e : K → Holding d) :
    potential t A U C θ (references n m) (amplify n e) = n * potential t A U C θ m e := by
  simp only [potential,gain_amplify,target_amplify,local_amplify,Nat.cast_mul]
  ring

end VASS.Ordinary.Travel.Pricing.Shorten
