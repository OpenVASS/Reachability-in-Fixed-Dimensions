import Statements.MixedSix
import Proofs.Upper.MixedStart.Theorem
import Proofs.Upper.MixedDescent.Opening
import Proofs.Upper.FiniteDescent.Theorem

/-! The fixed batch parameter includes both the initial description
and every future change. There is no hypothesis on interior stocks. -/

namespace VASS.Ordinary

open Budget Raw Raw.Terminal Raw.Terminal.Mixed

theorem six_chain : SixChain := by
  obtain ⟨a,b,c,hstart⟩ := start_jobs
  obtain ⟨q,hq⟩ := opening_bound c
  obtain ⟨z,hstep⟩ := change_step b
  obtain ⟨v,hv⟩ := elementary_descent q z
  refine ⟨v,?_⟩
  intro d L s hd hp
  let K := elementary c L
  let e : Entry := ⟨L,elementary a L,K⟩
  let n := opening d K
  obtain ⟨he,t,ht,hs⟩ := hstart hd hp.dim hp.ready hp.size
  have hk : K ≤ n := Nat.le_add_right ..
  have hn : d ≤ n := hp.dim.trans (he.1.trans hk)
  have first : ∃ x ≤ n, ∃ w ≤ n, Mixed.State s e b x w :=
    ⟨K,hk,_,initial_weight t e hs rfl,he,t,ht,hs,rfl⟩
  obtain ⟨y,hy,run⟩ := hv L n s.Closed (Mixed.State s e b) (hq d L hp.dim)
    first (fun x w => hstep s e n x w hd hn hp)
  exact Chain.Exec.weaken run hy

end VASS.Ordinary
