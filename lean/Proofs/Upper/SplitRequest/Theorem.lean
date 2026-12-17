import Proofs.Upper.SplitRequest.Supply

/-! Apply the uniform separation of residuals to the true visit
letters. The number of visits and the bound on letter columns
determine the separation coefficient. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

theorem split_request : SplitRequest := by
  obtain ⟨c,hc⟩ := split_residual
  refine ⟨c,?_⟩
  intro d P n a b K G A T R x cs α E hk hr hR hv hn hp ha hl hx hy
  obtain ⟨ds,p,hd,h,hdp,hg,hm,hu,he⟩ := bounded_physical hk hr hR hv hn hp ha hl hx hy
  obtain ⟨q,r,hs⟩ := hc d n (columnBound d P) Visit.letter Letter.generates T R cs p
    hR (letter_columns d P) hn h.debts h.signs
  have hb : ∀ k, ∀ i ∈ R,
      (moves (cs.take k)).sum i = (moves (ds.take k)).sum i + (q.take k).sum i := by
    intro k i hi
    rw [he k,Pi.add_apply,prefix_fixed hs.fixed k i hi]
  exact ⟨ds,p,q,r,hd,h,hdp,hg,hs,hm,small_bound hs hu,transfer_split hs h.account,hb,
    prefix_supply hR hp hb⟩

end VASS.Ordinary.Raw.Terminal.Retain
