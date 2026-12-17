import Proofs.Upper.ReversePayment.Account

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}

noncomputable def Quote.jumpAt (q : Quote I J) (P : Job n I J) (v : K → Step n I J)
    (x : K → ℝ) (k : Fin (n+1)) :=
  ∑ i, if 0 < k.val ∧ k.val < n ∧ q.rate k i < q.rate (k.val-1) i
    then P.stock v x k i else 0

omit [Fintype J] in
theorem jumpAt_nonneg (hp : Plan P v x) (hy : 0 ≤ P.request) (q : Quote I J)
    (k : Fin (n+1)) : 0 ≤ q.jumpAt P v x k := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hp.stock_nonneg hy (Nat.le_of_lt_succ k.isLt) i
  exact le_rfl

private theorem cost_boundary {r s u : ℝ} (hu : 0 ≤ u) (hrs : r ≤ s) :
    (if max 1 r = max 1 s then
      |(if 0 < r then u else 0) - (if 0 < s then u else 0)|
    else (if 0 < r then u else 0) + (if 0 < s then u else 0)) ≤
      2 * (if r < s then u else 0) := by
  rcases hrs.eq_or_lt with e|e
  · subst s
    simp
  rw [if_pos e]
  split
  · rw [abs_le]
    split_ifs <;> constructor <;> linarith
  split_ifs <;> linarith

theorem boundary_le (hp : Plan P v x) (hy : 0 ≤ P.request) (q : Quote I J)
    (hh : h ≤ n) (ht : t < h-1) :
    (∑ i, (q.back P v x h).seam t i) ≤
      2 * q.jumpAt P v x ⟨h-1-t,by omega⟩ := by
  have e : h - (t+1) = h-1-t := by omega
  have e' : h-1-(t+1) = h-1-t-1 := by omega
  rw [Fintype.sum_sum_type]
  have hj (j : J) : (q.back P v x h).seam t (.inr j) = 0 := by
    simp [Account.seam,Quote.back,Quote.carry,e]
  simp only [hj,Finset.sum_const_zero,add_zero,Quote.jumpAt,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Account.seam,Quote.back,Quote.carry,Sum.elim_inl,e,e',
    show 0 < h-1-t by omega, show h-1-t < n by omega,true_and]
  exact cost_boundary (hp.stock_nonneg hy (show h-1-t ≤ n by omega) i)
    (q.decreasing (Nat.sub_le _ _) i)

theorem charge_le (hp : Plan P v x) (hy : 0 ≤ P.request) (q : Quote I J)
    (hh : h ≤ n) : (q.back P v x h).charge h ≤ 2 * q.jumps P v x := by
  let f : ℕ → Fin (n+1) := fun t => ⟨h-1-t,by omega⟩
  let s := Finset.range (h-1)
  have hf : Set.InjOn f s := by
    intro t ht r hr e
    have he : h-1-t = h-1-r := congrArg Fin.val e
    have h₁ := Finset.mem_range.mp ht
    have h₂ := Finset.mem_range.mp hr
    omega
  calc
    _ ≤ ∑ t ∈ s, 2 * q.jumpAt P v x (f t) :=
      Finset.sum_le_sum fun t ht => boundary_le hp hy q hh (Finset.mem_range.mp ht)
    _ = 2 * ∑ k ∈ s.image f, q.jumpAt P v x k := by rw [Finset.sum_image hf,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun k _ _ => jumpAt_nonneg hp hy q k)) zero_le_two

end VASS.Linear.Timeline
