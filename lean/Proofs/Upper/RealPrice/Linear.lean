import Proofs.Upper.RealPrice.Multiplicity
import Proofs.Upper.ConePrices.Natural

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

def realCount (m : K → ℕ) (a : K) : ℝ := m a

variable [Fintype K]

theorem length_eq (t : K → Term d I J) (m : K → ℕ) (L M : ℕ) :
    realCount m ⬝ᵥ lengths t = (size (beginAt t m L M) : ℝ) := by
  simp [realCount,lengths,dotProduct,size,lengthSum,words,beginAt,Holding.inventory]

theorem gain_cast [Fintype I] (t : K → Term d I J) (m : K → ℕ) (L M : ℕ) :
    realCount m ⬝ᵥ costs t = gain t m (beginAt t m L M) := by
  rw [dotProduct,gain]
  apply Finset.sum_congr rfl
  intro a _
  simp only [realCount,costs,words,beginAt,Holding.inventory,Term.gain,value,readings_copies,
    dotProduct_smul,smul_eq_mul,Nat.cast_one]
  ring

theorem local_cast [Fintype P] (t : K → Term d I J) (U : K → P → Arc d → ℤ)
    (m : K → ℕ) (L M : ℕ) :
    realCount m ⬝ᵥ deviations t U = (localSize U (words (beginAt t m L M)) : ℝ) := by
  rw [dotProduct,localSize,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [realCount,deviations,words,beginAt,Holding.inventory,reading_copies,column]
  rw [← Nat.cast_mul]
  exact congrArg Nat.cast (normI_scale _ _).symm

theorem cast_normI [Fintype O] (v : O → ℤ) : (normI v : ℝ) = ∑ i, |(v i:ℝ)| := by
  simp [normI]

theorem target_cast [Fintype O] (t : K → Term d I J) (A : K → O → Arc d → ℤ)
    (m : K → ℕ) (L M : ℕ) :
    imbalance (column t A) (realCount m) = (target A (beginAt t m L M) : ℝ) := by
  rw [imbalance,target,cast_normI]
  apply Finset.sum_congr rfl
  intro i _
  simp only [observe,words,beginAt,Holding.inventory,reading_copies,Linear.evaluate,column,
    realCount,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

variable [Fintype I] [Fintype J] [Fintype O] [Fintype P]

theorem natural (h : Rules S t A U b θ E M D R) (hb : b ≤ θ)
    (hd : rayLimit (Fintype.card K) (Fintype.card O) S.input M S.coeff E ≤ D)
    (hm : Linear.Bounded (rayCount (Fintype.card K) (Fintype.card O) S.input M) m) :
    Estimate t A U S.coeff E θ (realCount m) := by
  rw [Estimate,local_cast _ _ _ S.input M,gain_cast _ _ S.input M,
    target_cast _ _ _ S.input M,length_eq _ _ S.input M]
  exact nonnegative h hb hd hm

end Rays

end VASS.Ordinary.Travel.Pricing.Shorten
