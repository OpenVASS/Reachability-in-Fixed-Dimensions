import Proofs.Upper.Eliminate.Uniform
import Proofs.Upper.Eliminate.Cutoff
import Proofs.Upper.Uniform

/-! A single shallow traversal reduces the unrestricted odd case
to the even bound without increasing the hierarchy index. -/

namespace VASS.Ordinary

open Eliminate

theorem Eliminate.controlled_reduction : ControlledReduction := by
  obtain ⟨c,hc⟩ := coordinate_bound
  let k := c+1
  obtain ⟨b,hb⟩ := size_cutoff k
  refine ⟨k,b,?_⟩
  intro d A i hi H
  have hs : 2^A.size ≤ elementary k A.size :=
    (F_two_pow _).trans ((F_mono 2 ((Nat.le_add_right _ _).trans
      (elementary_ge c _))).trans (elementary_step c _))
  have hx := (A.endpoint_lt A.source_le i).le.trans hs
  have hy := (A.endpoint_lt A.target_le i).le.trans hs
  have he : ∀ u v y, Run A.graph A.source u y → Run A.graph y v A.target →
      y.stock i ≤ elementary k A.size := by
    intro u v y hu hv
    exact (hc A i hi _ (hu.append hv) _ _ _ rfl hu).trans
      ((le_F _ _).trans (elementary_step _ _))
  have h := exact_reduction A i _ hx hy he
  exact ⟨h.1,h.2.1,hb A i hx hy⟩

theorem EvenBound.shallow (h : EvenBound) : OddShallowBound := by
  obtain ⟨a,ha⟩ := h
  intro c
  obtain ⟨b,hb⟩ := size_cutoff c
  obtain ⟨k,hk⟩ := (Price.basic.elementary b).elementary a
  refine ⟨k,?_⟩
  intro d A H hw
  obtain ⟨hd,ho,he⟩ := H
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨i,n,hn⟩ := he hw
  obtain ⟨hx,hy⟩ := hn.endpoints
  let R := remove i (elementary c A.size) A
  have eqv (m) := cutoff_equivalence A i _ hx hy m
  have hr : Reachable R := ((eqv n).mpr hn).reachable
  have ht := ha d R (by unfold evenCase;omega) hr
  have hl : elementary a R.size ≤ elementary k A.size :=
    (elementary_mono a (hb A i hx hy)).trans (hk _)
  rw [show floorIndex (d+1) = floorIndex d by unfold floorIndex;omega]
  exact ((eqv _).mp ht).short.mono (F_mono _ hl)

theorem EvenBound.odd_controlled (h : EvenBound) : OddControlledBound := by
  obtain ⟨c,hc⟩ := coordinate_bound
  obtain ⟨b,hb⟩ := h.shallow c
  refine ⟨b,?_⟩
  rintro d A ⟨hd,ho,i,hi⟩ hw
  apply hb d A ⟨hd,ho,?_⟩ hw
  rintro ⟨w,he⟩
  exact ⟨i,w.length,w,he,le_rfl,hc A i hi w he⟩

theorem OddControlledBound.search (h : OddControlledBound) :
    SearchBound oddControlled floorIndex := by
  apply WitnessBound.search h
  intro d A hd
  have := A.width_le
  unfold oddControlled at hd
  unfold floorIndex
  omega

theorem OddShallowBound.search (h : OddShallowBound) (c : ℕ) :
    SearchBound (oddShallow c) floorIndex := by
  apply WitnessBound.search (h c)
  intro d A hd
  have := A.width_le
  unfold oddShallow at hd
  unfold floorIndex
  omega

end VASS.Ordinary
