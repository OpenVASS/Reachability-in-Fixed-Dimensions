import Proofs.Upper.RetentionCost.Precision

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}
    {g : ℕ} {k : K} {F : Account I} {date : K → ℕ} {c : K → I → ℝ}
    {C X Y : ℝ}

omit [Fintype I] [Fintype J] in
theorem Plan.start_nonneg (hp : Plan P v x) (hy : 0 ≤ P.request) : 0 ≤ P.start := by
  intro i
  simpa [Job.stock] using hp.stock_nonneg hy (Nat.zero_le n) i

omit [Fintype J] in
theorem Plan.zero (hp : Plan P v x) (hc : P.Consistent) (hy : size P.request ≤ 0) :
    Plan P v 0 := by
  have he : P.request = 0 := by
    funext i
    exact le_antisymm ((Finset.single_le_sum (f := P.request)
      (fun j _ => hc.request j) (Finset.mem_univ i)).trans hy) (hc.request i)
  have hb (j : J) : 0 ≤ usage v x j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp.nonneg k) (hc.fees _ (hp.legal k) j)
  refine ⟨hp.legal,le_rfl,fun h _ i => ?_,fun j => ?_⟩
  · simpa [Job.need,he,Job.stock] using hp.start_nonneg hc.request i
  simpa [usage] using (hb j).trans (hp.fees j)

theorem retention_cost : RetentionCost := by
  intro n I J _ _ P B C hb hc hP hz hp ht
  have hu := size_nonneg hP.request
  rcases hu.eq_or_lt with hy|hy
  · obtain ⟨K,fi,v,x,h⟩ := hp
    refine ⟨K,fi,v,0,h.zero hP hy.ge,?_,?_,fun t _ => ?_⟩
    · simp [motion,cost]
    · simp [cost,← hy]
    have hl := size_nonneg (h.start_nonneg hP.request)
    have e : P.stock v 0 t = P.start := by ext; simp [Job.stock]
    rw [e]
    exact le_mul_of_one_le_left hl (by linarith)
  obtain ⟨δ,hd,he,he',hdY,hdX⟩ := precision n hb hc hy (size P.start)
  obtain ⟨K,fi,v,x,h,hs⟩ := price_filter P B δ hb hd he hP.request hz hp
  obtain ⟨D,fd,w,hw,ht'⟩ := ht v h.legal
  obtain ⟨q,_,hw',hj,ha,hr⟩ := hs w hw
  have hl := fun t (hh : t ≤ n) => prefix_cost ht' h hP hc hj hw' hr hd he' hh
  have hv := fun k => hz _ (h.legal k)
  exact ⟨K,fi,v,x,h,motion_le hv h.nonneg n,finish_cost hc hd he' hdY ha (hl n le_rfl),
    fun t hh => protect_stock h hP.request hv hc hh hdX (hl t hh)⟩

end VASS.Linear.Timeline
