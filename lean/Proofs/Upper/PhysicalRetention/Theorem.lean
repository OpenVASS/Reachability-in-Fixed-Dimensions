import Proofs.Upper.PhysicalRetention.Visit

/-! The same bound is uniform over all subsets of tested coordinates.
In particular this strengthening needs no change in the selection index. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L H M : ℕ} {G : List (Arc d)} {A : Chunk d}
  {T R J : Finset (Fin d)} {x y z : Stock d} {p q r : List (Stock d)}
  {I : Letter d P} {C : Visit d P} {cs ds : List (Visit d P)}
  {S : Positions d n P} {N : Type} [Fintype N]
  {e : N → Timeline.Step n T (Fee d P)} {μ : N → ℝ} {f : Fin n → Stock d}

theorem uniform_physical (hp : UniformPrices) : UniformPhysical := by
  obtain ⟨c,hc,hp⟩ := hp
  refine ⟨c+10+1,by omega,?_⟩
  intro d G A T P L hd hP hl hg
  refine physical_retention hg ?_ ?_ (hp G A.waiting T P L hd hP hl hg)
  · exact (show 1 ≤ L+c by omega).trans (selectionCost.ge ..)
  exact (Nat.mul_le_mul_left 10
    (selectionCost.mono (show c ≤ c+10 by omega) le_rfl le_rfl le_rfl)).trans
    (selectionCost.product (by decide : 2 ≤ 3) (by omega))

theorem UniformPhysical.forget (h : UniformPhysical) : UniformRetention := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun G A T P L hd hp hl hg => (h G A T P L hd hp hl hg).forget⟩

end VASS.Ordinary.Raw.Terminal.Retain
