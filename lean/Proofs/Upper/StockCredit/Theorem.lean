import Proofs.Upper.StockCredit.Clients

/-! Simultaneous settlement at the designated pool. The old pool supplies the
draws and keeps the remainder. Only the sum at the new pool is needed. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}

theorem settle (h : Preserves (p++u) (q++v)) (ha : Preserves a (r++u)) :
    Preserves (p++a) (q++[(r++v).sum]) := by
  refine Preserves.trans (q := q++(r++v)) ?_ ((Preserves.refl _).append (.single _))
  obtain ⟨hs,hv⟩ := h
  obtain ⟨ht,he⟩ := ha
  simp only [List.sum_append,expense_append] at hs hv ht he
  constructor
  · rw [List.sum_append,List.sum_append,List.sum_append,← ht,add_left_comm,
      add_left_comm p.sum,hs]
  intro i
  have ht := hv i
  have hu := he i
  simp only [expense_append,Pi.add_apply] at ht hu ⊢
  linarith only [ht,hu]

theorem Clients.pool (h : Clients H D x p q c α u v)
    (ha : Preserves a (r++u)) (hy : ∀ i ∈ D, (x+c) i ≤ y i)
    (hz : ∀ i ∈ D, 0 ≤ (y+(p++a).sum) i) :
    Paid D y (q++[(r++v).sum]) ∧ Preserves (p++a) (q++[(r++v).sum]) := by
  have hp := h.paid.mono hy
  have hb := settle h.book ha
  refine ⟨hp.append (Paid.single (fun _ hi => hp.finish hi) ?_),hb⟩
  intro i hi
  have he := hz i hi
  rw [← hb.1,List.sum_append,List.sum_singleton,← add_assoc] at he
  exact he

theorem stock_credit : StockCredit := by
  intro d H D x p q c α u v h
  exact ⟨h.cover.1,h.cover.2,fun _ hi => h.bounds hi,h.paid,fun _ _ _ => h.pool⟩

end VASS.Ordinary.Raw.Terminal.Redemption
