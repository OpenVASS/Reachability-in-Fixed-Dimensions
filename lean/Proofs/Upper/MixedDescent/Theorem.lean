import Proofs.Upper.MixedDescent.Growth
import Proofs.Upper.MixedRoute.Round
import Proofs.Upper.MixedTree.Theorem

/-! A full round gives strict descent, or closes the original chain
with the accumulated allowance. No run is fixed at an internal port
after a replacement. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Linear

theorem change_step : ChangeStep := by
  intro b
  obtain ⟨a,u,v,hr⟩ := round_step b
  obtain ⟨c,hc⟩ := room_bound a u v
  refine ⟨c,?_⟩
  rintro d s e n L w hd hn hp hw ⟨he,t,ht,hs,rfl⟩
  have hinit := he.1.trans he.2.2.2
  have hL := hp.positive.trans_le hinit
  have hdim := hp.dim.trans hinit
  have hf : Bounded L (t.body Job.visit).first := ht.first.symm ▸ hp.first.mono hinit
  have hz : Bounded L (t.body Job.visit).last := ht.last.symm ▸ hp.last.mono hinit
  obtain ⟨A,m,F,hg,ha,project⟩ := Tree.flatten ht.valid hL hdim hs hf hz
  let X := 3*L+3
  have hx : L ≤ X := by unfold X; omega
  have hcount := (count_le t e L).trans hw
  have hj (i) := (ht.good _ (List.get_mem t.items i)).mono hx
  obtain ⟨hQ,ans⟩ := hr A F t.items.get e hg hcount (he.mono hx) ha hj
  let N := (elementary a)^[elementary v (d+n)] X
  let Q := elementary u N
  refine ⟨room Q,hc d n L hn,?_⟩
  rcases ans with done | ⟨i,change⟩
  · left
    have result := ht.project _ _ _ (project _ done)
    rw [ht.first,ht.last] at result
    exact result.weaken (Nat.le_add_right ..)
  exact .inr (update hd he ht hs (List.get_mem t.items i) hx hQ
    (hL.trans_le (hx.trans hQ)) change)

end VASS.Ordinary.Raw.Terminal.Mixed
