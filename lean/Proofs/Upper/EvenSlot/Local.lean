import Statements.EvenSlot
import Proofs.Upper.RankAllowance.Chains
import Proofs.Upper.Single.Initial

/-! A rank drop at a single strongly connected input may change
the graph and the controls. Apply the odd cap to its actual run
using the entry data, independently of control names. -/

namespace VASS.Ordinary.Raw

open Bounds Chain Terminal Terminal.Mixed

theorem odd_local : ∃ c, ∀ {d : ℕ} (J : Journey d) (L m : ℕ), 3 ≤ m → d ≤ L →
    Data J L → cycleRank J.graph ≤ 2*m+1 → Short J.instanceOf (cutoff (2*m-2) c L) := by
  obtain ⟨b,t,hb⟩ := Pair.odd_cap
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := ((((f.add f).add (.const 1))).add (.const t)).elementary b
  refine ⟨c,?_⟩
  intro d J L m hm hd h hr
  let X := L+L+1
  have hx : L ≤ X := by unfold X; omega
  obtain ⟨s,hs,hp,sz⟩ := split_visit _ _ _ _ L h.run h.length h.updates
  have ready : s.Problem X := by
    refine ⟨by unfold X; omega,hd.trans hx,?_,?_,?_,hs.mono hx⟩
    · have := h.length
      unfold X
      omega
    · rw [hp.first]
      exact h.start.mono hx
    rw [hp.last]
    exact h.finish.mono hx
  have run := carry_closed (hb m hm) ready (hp.rank _ (Nat.lt_succ_of_le hr))
  obtain ⟨w,hw,len⟩ := hp.project _ _ _ run
  rw [hp.first,hp.last] at hw
  have hmax : max X t ≤ X+t := max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  exact ⟨w,hw,len.trans (F_mono _ ((elementary_mono b hmax).trans (hc L)))⟩

theorem even_local : ∃ c, ∀ {d : ℕ} (J : Journey d) (L m : ℕ), 3 ≤ m → 0 < L →
    d ≤ L → Data J L → TopSlot J.instanceOf (2*m+2) →
    Short J.instanceOf (cutoff (2*m-2) c L) := by
  obtain ⟨a,ha⟩ := first_step
  obtain ⟨b,hb⟩ := odd_local
  obtain ⟨c,hc⟩ := ((elementary_start (id : ℕ → ℕ)).elementary a).elementary b
  refine ⟨c,?_⟩
  intro d J L m hm hp hd h ht
  have he : elementary b (elementary a L) ≤ elementary c L := hc L
  have hL := (Nat.le_add_right L a).trans (elementary_ge a L)
  rcases ha J L (2*m+2) hp hd h ht with short | ⟨K,hK,hr,project⟩
  · have hu := (Nat.le_add_right ..).trans ((elementary_ge b _).trans he)
    exact short.mono (hu.trans (le_F ..))
  exact project _ ((hb K _ m hm (hd.trans hL) hK hr).mono (F_mono _ he))

end VASS.Ordinary.Raw
