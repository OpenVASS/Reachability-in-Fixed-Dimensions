import Proofs.Upper.PhysicalRequest.Residual

/-! GP §2.1 and the estimate at the beginning of GP §2.2. The same
request coefficient covers all visits, independent of the number of
available returns inside any visit. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t : List (Stock d)}
    {C : Visit d P} {cs ds : List (Visit d P)} {α : ℝ}

theorem bounded_physical (hk : 1 ≤ K) (hr : PhysicalRetention G A P T K)
    (hR : R ⊆ T) (hv : Visits G A a b cs) (hn : cs.length ≤ n)
    (hp : Ledger.Paid T x (moves cs)) (ha : 0 ≤ α) (hl : Ceiling R x cs α)
    (hx : mass T x ≤ α) (hy : mass T (x+(moves cs).sum) ≤ α) :
    ∃ ds r, Visits G A a b ds ∧ Changes R cs ds r ∧ Ledger.Paid T x (moves ds) ∧
      Regular T K x ds ∧ travel Finset.univ (moves ds) ≤ (requestCost d K n:ℝ)*α ∧
      mass T (variation r.sum) ≤ (2+(requestCost d K n:ℝ))*α ∧
      ∀ k, (moves (cs.take k)).sum = (moves (ds.take k)).sum + (r.take k).sum := by
  obtain ⟨y,hreq,_,go⟩ := physical_request G A T R K hk hr hR a b cs x α hv hp ha hl
  obtain ⟨ds,r,hd,hc,hp',hg,hv',heq⟩ := go x hreq.reduced
  have ht : travel Finset.univ (moves ds) ≤ requestCost d K n * α := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (requestCost.mono hn)) ha)
    linarith only [hv',travel_nonneg Finset.univ (moves ds)]
  refine ⟨ds,r,hd,hc,hp',hg,ht,hc.physical_bound hp hx hy ht,?_⟩
  intro k
  rw [← (heq k).1,List.sum_append]

end VASS.Ordinary.Raw.Terminal.Retain
