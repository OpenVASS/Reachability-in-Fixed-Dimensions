import Proofs.Upper.RetentionCost.Apply

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}
    {C X Y : ℝ}

theorem precision (n : ℕ) (hb : 1 ≤ B) (hc : 1 ≤ C) (hy : 0 < Y) (X : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ B * ((n:ℝ)+1)*δ ≤ 1 ∧ B * δ ≤ 1 ∧ δ ≤ Y ∧
      (0 < X → 12 * C * δ ≤ X) := by
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hc' : 0 < C := zero_lt_one.trans_le hc
  let t := if 0 < X then X / (12*C) else 1
  let e := B * ((n:ℝ)+1)
  have ht : 0 < t := by unfold t; split <;> positivity
  have he : 0 < e := by unfold e; positivity
  let δ := min (min t Y) (1 / e)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : e * δ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ he).mp (min_le_right _ _)
  refine ⟨δ,hd,hu,?_,(min_le_left _ _).trans (min_le_right _ _),?_⟩
  · have : B ≤ e := by
      unfold e
      nlinarith only [mul_nonneg hb'.le (Nat.cast_nonneg (α := ℝ) n)]
    exact (mul_le_mul_of_nonneg_right this hd.le).trans hu
  intro hx
  have hd' : δ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  rw [show t = X/(12*C) from if_pos hx] at hd'
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hd'

omit [Fintype J] in
theorem finish_cost (hc : 1 ≤ C) (hd : 0 < δ) (he : B * δ ≤ 1)
    (hy : δ ≤ Y) (ha : q.active P v x n ≤ Y + B * δ^2)
    (hl : B * cost v x n ≤ 2*C * (q.active P v x n + 3 * δ)) :
    B * cost v x n ≤ 10*C * Y := by
  have he' : B * δ^2 ≤ δ := by
    rw [sq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he hd.le).trans (by rw [one_mul])
  have h : q.active P v x n + 3 * δ ≤ 5 * Y := by linarith only [hy,ha,he']
  exact hl.trans ((mul_le_mul_of_nonneg_left h (show 0 ≤ 2*C by linarith)).trans
    (by apply le_of_eq;ring))

theorem protect_stock (hp : Plan P v x) (hy : 0 ≤ P.request)
    (hv : ∀ k, (v k).Bounded B) (hc : 1 ≤ C) (hh : h ≤ n)
    (hx : 0 < size P.start → 12 * C * δ ≤ size P.start)
    (hl : B * cost v x h ≤ 2*C * (q.active P v x h + 3 * δ)) :
    size P.start ≤ 6*C * size (P.stock v x h) := by
  have hs := size_nonneg (hp.stock_nonneg hy hh)
  have hu := mul_le_mul_of_nonneg_right hc hs
  rcases le_or_gt (size P.start) 0 with hn|hn
  · linarith
  have he := mul_le_mul_of_nonneg_left (hp.active_le hy q hh)
    (show 0 ≤ C from zero_le_one.trans hc)
  linarith only [he,hu,hl,hx hn,stock_drift P v hp.nonneg h,motion_le hv hp.nonneg h]

end VASS.Linear.Timeline
