import Statements.SharedVisit
import Proofs.Upper.SharedVisit.Cancel
import Proofs.Upper.RangeService.Word

/-! No receiving visit is needed when the buffer on the deleted rows is zero
and the older tests support the physical space. Each replacement can
then be returned at its own cuts. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q f g u v r s t : List (Stock d)} {α β δ ε : ℝ}

theorem immediate_clients {w : List (Site d)}
    (hc : Clients H D x p (w.map Site.move) c α u v) (hs : Supported D H) (hz : c ≤ 0)
    (hw : AtPeaks G A M h a b w) (hn : w.length ≤ N) :
    Outer.Service G A D x a b M h N p :=
  ⟨w,hw,hn,hc.cancel_buffer hs hz⟩

theorem ZeroTakes.smaller (hz : ZeroTakes G A H D M h N a b p) (hs : Supported D H)
    {k : ℕ} (hk : k ≤ b+1) : Outer.SmallerPieces G A D a k M h N p := by
  intro i j R y u hi hij hj hR hu hsub h₀ hf hx
  obtain ⟨w,f,g,r,s,hw,hn,hr,hp',hc⟩ :=
    hz i j R y u hi hij (Nat.le_of_lt_succ (hj.trans_le hk)) hR hu hsub h₀ hf hx
  exact ⟨w,hw,hn,hr.cancel_buffer hs hc,hp'⟩

theorem zero_service (ho : OfferedList G A a b p) (hp : Ledger.Paid D x p)
    (he : Eases D x p n) (hs : Supported D H) (hz : ZeroTakes G A H D M h N a b p) :
    Outer.Service G A D x a b M h (n*N) p :=
  Outer.fixed_eases ho hp he (hz.smaller hs le_rfl)

theorem zero_range {cs : List (Visit d P)} {B : ℕ}
    (hk : B*N ≤ M) (hv : Visits G A a b cs)
    (hp : Ledger.Paid D x (moves cs)) (he : Easy D B x cs) (hs : Supported D H)
    (hz : ZeroTakes G A H D M h N a (b-1) (moves cs)) :
    ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Outer.Service G A D x i j M h (cs.length*M) (moves cs) :=
  Outer.easy_service hk hv hp he (hz.smaller hs (by omega))

end VASS.Ordinary.Raw.Terminal.Redemption
