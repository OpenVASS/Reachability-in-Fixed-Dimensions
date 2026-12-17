import Proofs.Upper.SharedVisit.Gather
import Proofs.Upper.SharedVisit.Zero

/-! A single receiving visit suffices for all prior pieces. Its own unused
movement and all returned movements are pooled at one cut. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q f g u v r s t : List (Stock d)} {α β δ ε : ℝ}

theorem shared_visit (ho : OfferedList G A a b p) (hp : Ledger.Paid D x p)
    (he : Eases D x p n) (hc : C.Valid G A) (ht : AllRaised G A h C.last)
    (hb : b ≤ C.last) (hm : P + visitCap d P P ≤ M) (hβ : 0 ≤ β) (hs : n*β ≤ 1)
    (hw : Takes G A H D C M h N β ε a b p)
    (hx : ∀ l ∈ D, x l + n*ε ≤ y l) (hy : ∀ l ∈ D, 0 ≤ (y+(p++C.moves).sum) l) :
    Outer.Service G A D y a C.last M h (n*N+1) (p++C.moves) := by
  obtain ⟨w,u,v,c,α,hp',hn,hc',hb',hu,hv⟩ := gather hβ ho hp he hw
  have hu' := full_grant hc.admits (mul_nonneg (Nat.cast_nonneg n) hβ) hs hu
  have hx' : ∀ l ∈ D, (x+c) l ≤ y l := by
    intro l hl
    exact (add_le_add le_rfl (hb' l hl)).trans (hx l hl)
  obtain ⟨Y,hY,hpaid,hpres⟩ := visit_credit G A C H D x y c α p u v w hc ht hm
    (hp'.sub le_rfl hb) hc' hu' hv hx' hy
  exact ⟨w++[Y],hY,by rw [List.length_append]; exact Nat.succ_le_succ hn,hpres,hpaid⟩

end VASS.Ordinary.Raw.Terminal.Redemption
