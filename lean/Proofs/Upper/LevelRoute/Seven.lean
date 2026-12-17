import Statements.SevenPlane
import Proofs.Upper.LevelRoute.Theorem
import Proofs.Upper.OddPrice.Plane
import Proofs.Upper.Axes.Component
import Proofs.Upper.MixedDescent.Six

/-! Width seven only needs closure on positive six-dimensional planes.
A run with one bounded coordinate can use the established width-six bound. -/

namespace VASS.Ordinary

open Bounds Raw Raw.Terminal Linear.Grouping

private theorem seven_bounded (a : ℕ) :
    ∃ b, ∀ (A : Instance 7) (i : Fin 7) (n : ℕ),
      Eliminate.BoundedRun A i (elementary a A.size) n → Short A (cutoff 3 b A.size) := by
  obtain ⟨c, hc⟩ := six_upper.1
  obtain ⟨s, hs⟩ := Eliminate.size_cutoff a
  obtain ⟨b, hb⟩ := (Price.basic.elementary s).elementary c
  refine ⟨b, ?_⟩
  intro A i n hrun
  obtain ⟨hx, hy⟩ := hrun.endpoints
  let R : Instance 6 := Eliminate.remove i (elementary a A.size) A
  have eqv (m : ℕ) := Eliminate.cutoff_equivalence A i _ hx hy m
  have hr : Reachable R := ((eqv n).mpr hrun).reachable
  have hw : Short R (cutoff 3 c R.size) := hc 6 R rfl hr
  have hsize : elementary c R.size ≤ elementary b A.size :=
    (elementary_mono c (hs A i hx hy)).trans (hb A.size)
  exact ((eqv _).mp hw).short.mono (F_mono 3 hsize)

theorem seven_hyperplane_of_plane (h : SevenPlane) :
    WitnessBound (fun d A => d = 7 ∧ Hyperplane A.graph) floorIndex := by
  obtain ⟨a, hroute⟩ := level_route
  obtain ⟨c, hclosed⟩ := h
  obtain ⟨b, hb⟩ := (Price.basic.elementary a).elementary c
  obtain ⟨k, hk⟩ := coordinate_bound
  obtain ⟨e, he⟩ := seven_bounded k
  refine ⟨max b e, ?_⟩
  rintro d A ⟨rfl, hplane⟩ hreach
  rcases OddPrice.plane_or_controlled hplane with ⟨i, hi⟩ | ⟨H, hsub, hdim, hav⟩
  · obtain ⟨w, hw⟩ := hreach
    have hn : Eliminate.BoundedRun A i (elementary k A.size) w.length :=
      ⟨w, hw, le_rfl, hk A i hi w hw⟩
    exact (he A i w.length hn).mono (cutoff_enlarge (le_max_right _ _) 3 _)
  obtain ⟨s, hproblem, hrep, hlevel⟩ := hroute A H hsub hreach
  have hrun := hclosed (show dimension H = 6 by omega) hav hproblem hlevel
  obtain ⟨w, hw, hlen⟩ := hrep.project _ _ _ hrun
  rw [hrep.first, hrep.last] at hw
  exact ⟨w, hw, hlen.trans ((F_mono 3 (hb A.size)).trans
    (cutoff_enlarge (le_max_left _ _) 3 _))⟩

theorem seven_of_plane (h : SevenPlane) :
    WitnessBound (fun d A => d = 7 ∧ A.stronglyConnected) floorIndex ∧
    SearchBound (fun d A => d = 7 ∧ A.stronglyConnected) floorIndex := by
  obtain ⟨a, ha⟩ := seven_hyperplane_of_plane h
  obtain ⟨b, hb⟩ := price_reduction
  obtain ⟨c, hc⟩ := (Price.basic.elementary b).elementary a
  obtain ⟨k, hk⟩ := flexible_split
  obtain ⟨e, he⟩ := seven_bounded k
  have hw : WitnessBound (fun d A => d = 7 ∧ A.stronglyConnected) floorIndex := by
    refine ⟨max c (max k e), ?_⟩
    rintro d A ⟨rfl, hsc⟩ hreach
    by_cases hp : Priced A.graph
    · obtain ⟨B, hplane, hsize, hr, eqv⟩ := hb A hp
      have hshort := ha 7 B ⟨rfl, hplane⟩ (hr.mpr hreach)
      have hbound : elementary a B.size ≤ elementary c A.size :=
        (elementary_mono a hsize).trans (hc A.size)
      exact ((eqv _).mp hshort).mono ((F_mono 3 hbound).trans
        (cutoff_enlarge (le_max_left _ _) 3 _))
    rcases hk A hsc hp hreach with ⟨i, n, hn⟩ | hshort
    · exact (he A i n hn).mono
        (cutoff_enlarge ((le_max_right k e).trans (le_max_right c _)) 3 _)
    exact hshort.mono ((le_F 3 _).trans
      (cutoff_enlarge ((le_max_left k e).trans (le_max_right c _)) 3 _))
  refine ⟨hw, hw.search ?_⟩
  rintro d A ⟨rfl, _⟩
  exact ⟨le_rfl, (show 3 ≤ 7 by decide).trans A.width_le⟩

end VASS.Ordinary
