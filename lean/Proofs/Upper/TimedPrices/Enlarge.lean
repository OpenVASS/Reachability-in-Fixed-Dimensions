import Proofs.Upper.TimedPrices.Bounds

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}

def extend (D : Type) (x : K → ℝ) : K ⊕ D → ℝ := Sum.elim x 0

omit [Fintype I] [Fintype J] in
theorem stock_extend (P : Job n I J) (v : K → Step n I J) (w : D → Step n I J)
    (x : K → ℝ) (h : ℕ) :
    P.stock (Sum.elim v w) (extend D x) h = P.stock v x h := by
  ext i; simp [Job.stock,extend,Fintype.sum_sum_type]

omit [Fintype I] [Fintype J] in
theorem usage_extend (v : K → Step n I J) (w : D → Step n I J) (x : K → ℝ) :
    usage (Sum.elim v w) (extend D x) = usage v x := by
  ext j; simp [usage,extend,Fintype.sum_sum_type]

omit [Fintype I] [Fintype J] in
theorem cost_extend (v : K → Step n I J) (w : D → Step n I J) (x : K → ℝ) (h : ℕ) :
    cost (Sum.elim v w) (extend D x) h = cost v x h := by
  simp [cost,extend,Fintype.sum_sum_type]

theorem revenue_extend (v : K → Step n I J) (w : D → Step n I J) (x : K → ℝ)
    (m : Fin (n+1) → I → ℝ) (a : J → ℝ) (h : ℕ) :
    revenue (Sum.elim v w) (extend D x) m a h = revenue v x m a h := by
  simp [revenue,extend,Fintype.sum_sum_type]

omit [Fintype I] [Fintype J] in
theorem Plan.enlarge (hp : Plan P v x) (hw : ∀ j, P.legal (w j)) :
    Plan P (Sum.elim v w) (extend D x) where
  legal := Sum.rec hp.legal hw
  nonneg := Sum.rec hp.nonneg (fun _ => le_rfl)
  paid := fun h hh => by rw [stock_extend]; exact hp.paid h hh
  fees := by rw [usage_extend]; exact hp.fees

theorem Certificate.restrict (hc : Certificate P (Sum.elim v w) (extend D x) m a η) :
    Certificate P v x m a η ∧ ∀ j, profit m a (w j) ≤ (w j).cost := by
  refine ⟨⟨hc.cuts,hc.fees,fun k => hc.control (.inl k),?_⟩,fun j => hc.control (.inr j)⟩
  simpa only [cost_extend,revenue_extend,usage_extend,stockGap,stock_extend] using hc.gap

end VASS.Linear.Timeline
