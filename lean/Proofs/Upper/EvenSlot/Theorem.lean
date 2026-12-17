import Proofs.Upper.EvenSlot.Slot

/-! The half index holds at width eight for a single component,
as well as for any number of components of rank at most seven. -/

namespace VASS.Ordinary

open Budget Bounds Raw Raw.Terminal Raw.Terminal.Mixed

theorem even_connected_upper : EvenConnectedUpper := by
  obtain ⟨c,hc⟩ := even_slot_witness
  obtain ⟨b,hb⟩ := six_upper.1
  have h : WitnessBound evenConnected (fun d => max 3 (d-4)) := by
    refine ⟨c+b,?_⟩
    rintro d A ⟨hd,sc⟩ hr
    unfold evenCase at hd
    change Short A (cutoff (max 3 (d-4)) _ _)
    by_cases he : d = 6
    · rw [show max 3 (d-4) = floorIndex d by unfold floorIndex; omega]
      exact (hb d A he hr).mono (F_mono _ (elementary_index (Nat.le_add_left ..) _))
    let m := d/2-1
    have hm : 3 ≤ m := by unfold m; omega
    have ht : TopSlot A (2*m+2) := by
      rw [show 2*m+2 = d by unfold m; omega]
      exact full_top sc
    rw [show max 3 (d-4) = 2*m-2 by unfold m; omega]
    exact (hc A m hm ht hr).mono (F_mono _ (elementary_index (Nat.le_add_right ..) _))
  refine ⟨h,h.search ?_⟩
  rintro d A ⟨hd,_⟩
  have := A.width_le
  unfold evenCase at hd
  change 3 ≤ max 3 (d-4) ∧ max 3 (d-4) ≤ A.size
  omega

theorem eight_slot_upper : EightSlotUpper := by
  obtain ⟨a,ha⟩ := even_connected_upper.1
  obtain ⟨b,hb⟩ := odd_cap_witness
  have h : WitnessBound eightSlot floorIndex := by
    refine ⟨a+b,?_⟩
    rintro d A ⟨rfl,hs|hc⟩ hr
    · exact (ha 8 A ⟨⟨by decide,by decide⟩,hs⟩ hr).mono
        (F_mono 4 (elementary_index (Nat.le_add_right ..) _))
    exact (hb A 3 le_rfl hc hr).mono (F_mono 4 (elementary_index (Nat.le_add_left ..) _))
  refine ⟨h,h.search ?_⟩
  rintro d A ⟨rfl,_⟩
  have := A.width_le
  unfold floorIndex
  omega

end VASS.Ordinary
