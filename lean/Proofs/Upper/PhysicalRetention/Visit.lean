import Proofs.Upper.PhysicalRetention.Plan

/-! Use the actual positions of each offered movement and return
to the same inclusive interval after the price estimate. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L H M : ℕ} {G : List (Arc d)} {A : Chunk d}
  {T R J : Finset (Fin d)} {x y z : Stock d} {p q r : List (Stock d)}
  {I : Letter d P} {C : Visit d P} {cs ds : List (Visit d P)}
  {S : Positions d n P} {N : Type} [Fintype N]
  {e : N → Timeline.Step n T (Fee d P)} {μ : N → ℝ} {f : Fin n → Stock d}

theorem PhysicalRetention.forget (h : PhysicalRetention G A P T K) : Retention G A P T K := by
  intro C hv x y hp hy he
  obtain ⟨q,hq,hb,hm,_⟩ := h C hv x y hp hy he
  exact ⟨q,hq,hb,hm⟩

theorem physical_retention (hg : BoundUpdates G L) (hh : 1 ≤ H) (hk : 10*H ≤ K)
    (hc : PricesAt G A.waiting T P L H) : PhysicalRetention G A P T K := by
  intro C hv x y hp hy he
  obtain ⟨n,b,m,hm,hs,hf⟩ := record_positions hv.source hv.include_moves
  let S : Positions d n P := ⟨G,A.waiting,C.letter,b,m⟩
  rw [← hm] at hp he ⊢
  obtain ⟨f,ho,hb,hr,hw⟩ := physical_plan (S := S) hs hg hp hy he hh hk (hc S x y rfl rfl hs)
  exact ⟨_,hf f ho,hb,hr,hw⟩

end VASS.Ordinary.Raw.Terminal.Retain
