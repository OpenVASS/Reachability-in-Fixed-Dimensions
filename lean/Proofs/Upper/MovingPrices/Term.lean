import Statements.MovingPrices
import Proofs.Upper.ConstantPrice.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k l u : ℕ} {I J K O : Type}
  {A : Data} {m m' : Moment d I J K O}
  {z q : O → ℝ} {V : K → Frame I} {s : Finset O} {t : Term d I J} {T : O → I → ℤ}
  {b r f θ : ℝ} {i : O} {w : List (Arc d)}

variable [Fintype I]

theorem Term.Ready.weaken (ht : t.Ready L R b) (hb : b ≤ r) : t.Ready L R r := by
  refine ⟨ht.1,ht.2.1,fun j hj hl w hw => le_trans (ht.2.2 j hj hl w hw) ?_⟩
  unfold reserve
  gcongr

theorem Term.Ready.scale (ht : t.Ready L R b) (hr : 0 ≤ r) :
    ({ t with price := r • t.price, offset := r*t.offset } : Term d I J).Ready L R (r*b) := by
  refine ⟨ht.1,ht.2.1,?_⟩
  intro j hj hl w hw
  have hh := mul_nonneg hr (ht.2.2 j hj hl w hw)
  simp only [reserve,value,smul_dotProduct,smul_eq_mul] at *
  linarith only [hh]

variable [Fintype O]

theorem Term.Ready.pull_bound (ht : t.Ready A.entry R b)
    (hi : Fintype.card I ≤ A.width) (ho : Fintype.card O ≤ A.width) (hf : Fits 1 T)
    (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) (hw : w ⊆ t.query.graph) :
    |pull T z ⬝ᵥ readings t.map w| ≤ A.expense*r*w.length := by
  rw [pull_identity]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he (i) : |evaluate (T i) (readings t.map w)| ≤
      w.length * ((A.width * A.entry:ℕ) : ℝ) := by
    rw [← through_real]
    have hb := reading_bound hw (through_le hi hf ht le_rfl) i
    simpa only [Int.cast_abs,Int.cast_natCast,Nat.cast_mul,Nat.cast_natAbs,one_mul]
      using Nat.cast_le (α:=ℝ) |>.mpr hb
  calc
    _ ≤ ∑ _ : O, r * (w.length * ((A.width * A.entry:ℕ):ℝ)) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hz i) (he i) (abs_nonneg _) hr
    _ = Fintype.card O * (r * (w.length * ((A.width*A.entry:ℕ):ℝ))) := by simp
    _ ≤ A.width * (r * (w.length * ((A.width*A.entry:ℕ):ℝ))) := by gcongr
    _ = _ := by unfold Data.expense;push_cast;ring

theorem Term.Ready.move (ht : t.Ready A.entry R b)
    (hi : Fintype.card I ≤ A.width) (ho : Fintype.card O ≤ A.width) (hf : Fits 1 T)
    (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) :
    ({ t with price := t.price + pull T z } : Term d I J).Ready A.entry R (b + A.expense*r) := by
  refine ⟨ht.1,ht.2.1,?_⟩
  intro j hj hl w hw
  have he := (abs_le.mp (ht.pull_bound hi ho hf hr hz hw.1.1.trace.subset)).1
  have hh := ht.2.2 j hj hl w hw
  simp only [reserve,value,add_dotProduct] at *
  linarith only [he,hh]

end VASS.Ordinary.Travel.Pricing
