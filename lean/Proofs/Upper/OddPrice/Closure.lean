import Statements.PlaneClosure
import Proofs.Upper.OddPrice.Plane
import Proofs.Upper.Axes.Component

/-! Reduce the odd common-hyperplane class to the supplied
chain closure and the even-dimensional theorem. -/

namespace VASS.Ordinary.OddPrice

open Bounds Raw Raw.Terminal Linear.Grouping

theorem hyperplane_of_closure (h : PlaneClosure) (hr : LevelRoute) (he : EvenBound) :
    HyperplaneBound := by
  obtain ⟨a, hroute⟩ := hr
  obtain ⟨c, t, hclosed⟩ := h
  obtain ⟨b, hb⟩ := (((Price.basic.elementary a).add (.const t)).elementary c)
  obtain ⟨k, hk⟩ := he.odd_controlled
  refine ⟨max b k, ?_⟩
  rintro d A ⟨hd, ho, hplane⟩ hreach
  rcases plane_or_controlled hplane with hcontrol | ⟨H, hsub, hdim, hav⟩
  · exact (hk d A ⟨hd, ho, hcontrol⟩ hreach).mono (cutoff_enlarge (le_max_right _ _) _ _)
  obtain ⟨s, hproblem, hrep, hlevel⟩ := hroute A H hsub hreach
  let m := floorIndex d - 1
  have hm : 2 ≤ m := by unfold m floorIndex; omega
  have hdim' : dimension H = 2*m+2 := by unfold m floorIndex; omega
  have hindex : m+1 = floorIndex d := by unfold m floorIndex; omega
  have hrun := hclosed m hm hdim' hav hproblem hlevel
  obtain ⟨w, hw, hlen⟩ := hrep.project _ _ _ hrun
  rw [hrep.first, hrep.last] at hw
  have hmax : max (elementary a A.size) t ≤ elementary a A.size + t :=
    max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  have hsize : elementary c (max (elementary a A.size) t) ≤ elementary b A.size :=
    (elementary_mono c hmax).trans (hb A.size)
  rw [hindex] at hlen
  exact ⟨w, hw, hlen.trans ((F_mono _ hsize).trans (cutoff_enlarge (le_max_left _ _) _ _))⟩

theorem bounds_of_closure (h : PlaneClosure) (hr : LevelRoute) (he : EvenBound) :
    EvenBound ∧ OddComponentBound ∧ CeilingBound :=
  (hyperplane_of_closure h hr he).bounds

theorem decisions_of_closure (h : PlaneClosure) (hr : LevelRoute) (he : EvenBound) :
    SearchBound evenCase floorIndex ∧ SearchBound oddComponent floorIndex ∧
      SearchBound allCases ceilingIndex :=
  (hyperplane_of_closure h hr he).decisions

theorem component_of_closure (h : PlaneClosure) (hr : LevelRoute) (he : EvenBound) :
    OddComponentBound ∧ SearchBound oddComponent floorIndex :=
  ⟨(bounds_of_closure h hr he).2.1, (decisions_of_closure h hr he).2.1⟩

end VASS.Ordinary.OddPrice
