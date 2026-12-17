import Proofs.Upper.RankAllowance.Chains

/-! An odd bound on component ranks can be supplied independently
of the width. Deterministic search needs only the chosen index. -/

namespace VASS.Ordinary

open Budget Bounds Raw Raw.Terminal Raw.Terminal.Mixed

theorem odd_cap_witness : OddCapWitness := by
  obtain ⟨c,t,hc⟩ := Pair.odd_cap
  obtain ⟨a,ha⟩ := initial_size 0
  have hL : Within (elementaryFamily id) (initialSize 0) :=
    ⟨a,fun n => (show initialSize 0 n ≤ Profile.top 0 (initialSize 0 n) from
      Nat.le_add_left ..).trans (ha n)⟩
  obtain ⟨z,hz⟩ := (hL.add (.const t)).elementary c
  refine ⟨z,?_⟩
  intro d A m hm cap reach
  obtain ⟨s,hp,hg,hcap⟩ := route A cap reach 0
  have run := carry_closed (hc m hm) hp (hcap (2*m+2) (Nat.lt_succ_self _))
  obtain ⟨w,hw,len⟩ := hg.project _ _ _ run
  rw [hg.first,hg.last] at hw
  have h : max (initialSize 0 A.size) t ≤ initialSize 0 A.size + t :=
    max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  exact ⟨w,hw,len.trans (F_mono _ ((elementary_mono c h).trans (hz A.size)))⟩

theorem odd_cap_search : OddCapSearch := by
  obtain ⟨c,hc⟩ := odd_cap_witness
  obtain ⟨b,hb⟩ := budget_uniform c
  refine ⟨c,b,?_⟩
  intro d A m hm hd hcap
  refine ⟨(A.decide_iff _ _).trans ⟨Short.reachable,hc A m hm hcap⟩,?_⟩
  have := A.width_le
  exact (Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _).trans
    (hb _ _ (by omega) (by omega))

end VASS.Ordinary
