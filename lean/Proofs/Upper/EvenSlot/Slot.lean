import Proofs.Upper.EvenSlot.Local
import Proofs.Upper.RankAllowance.Cap

/-! Transfer the local drop to binary inputs with a single top slot. -/

namespace VASS.Ordinary

open Budget Bounds Raw Raw.Terminal Raw.Terminal.Mixed

theorem even_slot_witness : EvenSlotWitness := by
  obtain ⟨b,hb⟩ := even_local
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := ((h.add ((Within.const 2).pow h)).add (.const 1)).elementary b
  refine ⟨c,?_⟩
  rintro d A m hm ht ⟨w,hw⟩
  let L := A.size + 2^A.size + 1
  let J : Journey d := ⟨A.graph,w,A.source,A.target⟩
  have hL : A.size ≤ L := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have h₂ : 2^A.size ≤ L := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hd : Data J L := ⟨A.count_le.trans hL,
    fun _ h _ => (A.change_lt h _).le.trans h₂,hw,
    fun i => (A.endpoint_lt A.source_le i).le.trans h₂,
    fun i => (A.endpoint_lt A.target_le i).le.trans h₂⟩
  obtain ⟨u,hu,sz⟩ := hb J L m hm (Nat.succ_pos _) (A.width_le.trans hL) hd ht
  exact ⟨u,hu,sz.trans (F_mono _ (show elementary b L ≤ elementary c A.size from hc _))⟩

theorem even_slot_search : EvenSlotSearch := by
  obtain ⟨c,hc⟩ := even_slot_witness
  obtain ⟨b,hb⟩ := budget_uniform c
  refine ⟨c,b,?_⟩
  intro d A m hm hd ht
  refine ⟨(A.decide_iff _ _).trans ⟨Short.reachable,hc A m hm ht⟩,?_⟩
  have := A.width_le
  exact (Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _).trans
    (hb _ _ (by omega) (by omega))

end VASS.Ordinary
