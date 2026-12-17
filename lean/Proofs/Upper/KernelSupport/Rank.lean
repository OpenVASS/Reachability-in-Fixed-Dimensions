import Statements.KernelRoom
import Proofs.Upper.RankDefect.Loss

/-! The largest possible after-rank forces the upper of the two ambient
ranks. This determines both the silent rank and the residual waiting
rank without any assumption about the actual graph. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

namespace HardPiece

variable (ha : HardPiece G H J A n L r s h U)
include ha

theorem used_residual (hs : Reads G A K) :
    r + rankOn (cycleSpace K) A.after < rankOn (cycleSpace K) A.waiting := by
  obtain ⟨Z,hZ,he⟩ := ha.excess K hs
  exact lt_of_not_ge fun h => (not_le_of_gt he)
    (LocalProjection.of_global le_rfl ha.good.progress.1 h Z hZ)

theorem full_waiting (hg : cycleSpace G ≤ H) (ht : rankOn H A.waiting ≤ 2*r-2)
    (hu : r ≤ rankOn (cycleSpace G) A.after + 3) :
    rankOn (cycleSpace G) A.waiting = rankOn H A.waiting := by
  have := ha.used_residual (Reads.self ha.good)
  have := rankOn_le hg A.waiting
  omega

theorem top_kernel (hg : cycleSpace G ≤ H)
    (ho : Origin G H J A n L r (elementary b (L+s))) (hl : n < G.length)
    (hd : r ≤ rankOn H A.after + 3) :
    d = 2*r+2 ∧ rankOn H A.waiting = 2*r-2 ∧ rankOn H A.after + 3 = r ∧
      ∃ P, P ≤ n ∧ P ≤ L ∧ KernelFrame G H J A P L r s h U b := by
  have := ha.residual hg
  have := ha.silent
  have := rank_sum H A.waiting
  cases ho with
  | ordinary => omega
  | unknown => omega
  | prescribed P hH he _ hn hp ht hv hs =>
    have hk := rankOn_silent H ha.good.progress.1
    exact ⟨he,by omega,by omega,P,hn,hp,ha.good,ha.waiting,hv,ha.uncompressed,by omega,
      by omega,hs,ht⟩

theorem ten_kernel (hg : cycleSpace G ≤ H) (hw : Responsive J H)
    (ho : Origin G H J A n L r (elementary b (L+s))) (hl : n < G.length)
    (hr : r = 4) (hne : A.after.Nonempty) :
    d = 10 ∧ rankOn H A.waiting = 6 ∧ rankOn H A.after = 1 ∧
      ∃ P, P ≤ n ∧ P ≤ L ∧ KernelFrame G H J A P L 4 s h U b := by
  obtain ⟨i,hi⟩ := hne
  have := hw.rank (ha.waiting (ha.good.progress.1 hi)) hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha.top_kernel hg ho hl (by omega)
  subst r
  exact ⟨h₁,h₂,by omega,h₄⟩

end HardPiece
end VASS.Ordinary.Raw.Terminal.Outer
