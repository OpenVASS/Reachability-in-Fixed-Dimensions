import Proofs.Upper.ReversePayment.Account

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}

omit [Fintype I] [Fintype J] in
theorem reverse_rate (q : Quote I J) (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (h t : ℕ) (i : I ⊕ J) : 1 ≤ (q.back P v x h).rate t i := by
  rcases i with i|j
  · exact le_max_left _ _
  exact q.fee_high _

theorem reverse_input (q : Quote I J) (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (h : ℕ) : (∑ i, (q.back P v x h).input 0 i) = q.active P v x h := by
  have hu (j : J) : unspent v x h h j = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (by omega)
  simp [Quote.back,Quote.carry,Fintype.sum_sum_type,hu,Quote.active]

theorem reverse_value (q : Quote I J) (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (hz : z.time.val < h) :
    (q.back P v x h).rate (reverseDate h z) ⬝ᵥ q.reverseChange z = -q.profit z := by
  have e : h-1-reverseDate h z = z.time.val := by unfold reverseDate; omega
  simp only [dotProduct,Quote.back,e,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Quote.reverseChange,Quote.profit]
  rw [neg_sub,sub_eq_neg_add]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases q.high z.time i with hi|hi
  · simp [hi]
  simp [max_eq_right hi,show 0 < q.rate z.time i from zero_lt_one.trans_le hi]

theorem reverse_total (q : Quote I J) (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (h : ℕ) : (q.back P v x h).value (reverseDate h ∘ v) (q.reverseChange ∘ v)
      (through v x h) = -q.revenue v x h := by
  unfold Account.value Quote.revenue
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ht : (v k).time.val < h
  · simp [through,ht,reverse_value q P v x ht]
  simp [through,ht]

omit [Fintype I] [Fintype J] in
theorem reverse_cost (v : K → Step n I J) (x : K → ℝ) (h : ℕ) :
    (∑ k, through v x h k * (v k).cost) = cost v x h := by
  simp [through,cost,ite_mul]

end VASS.Linear.Timeline
