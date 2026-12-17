import Statements.ReducedHigher
import Proofs.Upper.KernelSupport.Rank

/-! An exact partition of the long cases at maximal after-rank. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

theorem HardPiece.outside (ha : HardPiece G H J A n L r s h U)
    (hg : cycleSpace G ≤ H) (ho : Origin G H J A n L r (elementary b (L+s)))
    (hr : ¬Remainder G H A n L r) :
    n < G.length ∧ r ≤ rankOn H A.after + 3 ∧ NoOpposite A.word A.after ∧
      (SmallSpace H L ∨ r ≤ rankOn (cycleSpace G) A.after + 3) := by
  have hn : n < G.length := lt_of_not_ge fun h => hr (.short h)
  have ht : r ≤ rankOn H A.after + 3 := by
    by_contra! h
    exact hr (.lower hn (by omega))
  obtain ⟨_,_,he,_⟩ := ha.top_kernel hg ho hn ht
  have hs : NoOpposite A.word A.after := by
    by_contra h
    unfold NoOpposite at h
    push Not at h
    exact hr (.mixed hn he h)
  refine ⟨hn,ht,hs,?_⟩
  apply or_iff_not_imp_left.mpr
  intro h
  by_contra! h'
  exact hr (.deficient hn he hs h (by omega))

theorem HardPiece.eight_outside (ha : HardPiece G H J A n L r s h U)
    (hg : cycleSpace G ≤ H) (hj : Supported J H) (hw : Responsive J H)
    (ho : Origin G H J A n L r (elementary b (L+s))) (hr : r = 3) :
    ¬Remainder G H A n L r := by
  obtain ⟨_,_,_,_,hL,_⟩ := ha.eight hg hj hw ho hr
  have hn := (ha.narrow hg hw hL.projected.le).2.1
  intro rem
  cases rem with
  | short => omega
  | lower => omega
  | mixed _ _ hc =>
    obtain ⟨p,u,v,_,_,_,he⟩ := hc
    rw [hL.final] at he
    exact he (by simp [Restores])
  | deficient => omega

end VASS.Ordinary.Raw.Terminal.Outer
