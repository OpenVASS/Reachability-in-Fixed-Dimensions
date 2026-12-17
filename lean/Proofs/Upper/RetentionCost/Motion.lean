import Statements.RetentionCost
import Proofs.Upper.ReversePayment.Theorem

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}
    {C X Y : ℝ}

theorem size_nonneg {s : I → ℝ} (hs : 0 ≤ s) : 0 ≤ size s :=
  Finset.sum_nonneg fun i _ => hs i

theorem motion_le (hv : ∀ k, (v k).Bounded B) (hx : 0 ≤ x) (h : ℕ) :
    motion v x h ≤ B * cost v x h := by
  unfold motion cost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  split
  · have hu : 0 ≤ ∑ i, |(v k).change i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have he : 0 ≤ ∑ j, |(v k).pay j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [(hv k).2,hu,he]) (hx k)
  simp

omit [Fintype J] in
theorem stock_drift (P : Job n I J) (v : K → Step n I J) (hx : 0 ≤ x) (h : ℕ) :
    size P.start ≤ size (P.stock v x h) + motion v x h := by
  simp only [Job.stock,size,Finset.sum_add_distrib,motion]
  rw [add_assoc,le_add_iff_nonneg_right,Finset.sum_comm (s := Finset.univ (α := I))
    (t := Finset.univ (α := K)),← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro k _
  by_cases e : (v k).time.val < h
  · simp only [if_pos e,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    rw [← mul_add]
    exact mul_nonneg (hx k) (neg_le_iff_add_nonneg'.mp (neg_le_abs _))
  simp [e]

omit [Fintype J] in
theorem Plan.active_le (hp : Plan P v x) (hy : 0 ≤ P.request) (q : Quote I J) (hh : h ≤ n) :
    q.active P v x h ≤ size (P.stock v x h) := by
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact hp.stock_nonneg hy hh i

omit [Fintype J] in
theorem Plan.active_nonneg (hp : Plan P v x) (hy : 0 ≤ P.request) (q : Quote I J) (hh : h ≤ n) :
    0 ≤ q.active P v x h := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hp.stock_nonneg hy hh i
  exact le_rfl

end VASS.Linear.Timeline
