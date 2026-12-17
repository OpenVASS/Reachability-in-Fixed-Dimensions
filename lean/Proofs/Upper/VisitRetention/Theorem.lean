import Proofs.Upper.VisitRetention.Cost
import Proofs.Upper.FreeSelection.Cost

namespace VASS.Ordinary.Raw.Terminal

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}
variable {H M : ℕ} {base : Fin n → Config d}

theorem visit_retention : VisitRetention := by
  intro d G A T P L H K hg hh hk hc C hv x y hp hy he
  obtain ⟨n,b,m,hm,hs,hf⟩ := record_positions hv.source hv.include_moves
  let S : Positions d n P := ⟨G,A.waiting,C.letter,b,m⟩
  rw [← hm] at hp he ⊢
  obtain ⟨f,ho,hb,hr⟩ := from_prices (S := S) hs hg hp hy he hh hk (hc S x y rfl rfl hs)
  exact ⟨_,hf f ho,hb,hr⟩

theorem uniform_transfer : UniformTransfer := by
  rintro ⟨c,hc,hp⟩
  refine ⟨c+10+1,by omega,?_⟩
  intro d G A T P L hd hP hl hg
  refine visit_retention G A T P L _ _ hg ?_ ?_ (hp G A.waiting T P L hd hP hl hg)
  · exact (show 1 ≤ L+c by omega).trans (selectionCost.ge ..)
  exact (Nat.mul_le_mul_left 10
    (selectionCost.mono (show c ≤ c+10 by omega) le_rfl le_rfl le_rfl)).trans
    (selectionCost.product (by decide : 2 ≤ 3) (by omega))

end Retain
end VASS.Ordinary.Raw.Terminal
