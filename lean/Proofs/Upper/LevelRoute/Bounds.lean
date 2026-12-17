import Proofs.Upper.LevelRoute.Theorem
import Proofs.Upper.OddPrice.Closure

/-! A single plane-closure hypothesis gives the even, odd strongly
connected and unrestricted ceiling bounds. The even specialization
takes the whole physical space. -/

namespace VASS.Ordinary

open Bounds Raw Raw.Terminal Linear.Ordered Linear.Grouping

theorem even_of_closure (h : PlaneClosure) : EvenBound := by
  obtain ⟨a, hroute⟩ := level_route
  obtain ⟨c, t, hclosed⟩ := h
  obtain ⟨b, hb⟩ := (((Price.basic.elementary a).add (.const t)).elementary c)
  refine ⟨b, ?_⟩
  rintro d A ⟨hd, hp⟩ hreach
  obtain ⟨s, hproblem, hrep, hlevel⟩ := hroute A ⊤ le_top hreach
  let m := floorIndex d - 1
  have hm : 2 ≤ m := by unfold m floorIndex; omega
  have htop : dimension (⊤ : Space d) = d := by simp [dimension, Stock]
  have hdim : dimension (⊤ : Space d) = 2*m+2 := by
    rw [htop]
    unfold m floorIndex
    omega
  have hav : ∃ z ∈ (⊤ : Space d), Available Finset.univ z :=
    ⟨fun _ => 1, Submodule.mem_top, fun _ => zero_le_one, fun _ _ => zero_lt_one⟩
  have hindex : m+1 = floorIndex d := by unfold m floorIndex; omega
  have hrun := hclosed m hm hdim hav hproblem hlevel
  obtain ⟨w, hw, hlen⟩ := hrep.project _ _ _ hrun
  rw [hrep.first, hrep.last] at hw
  have hmax : max (elementary a A.size) t ≤ elementary a A.size + t :=
    max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  have hsize : elementary c (max (elementary a A.size) t) ≤ elementary b A.size :=
    (elementary_mono c hmax).trans (hb A.size)
  rw [hindex] at hlen
  exact ⟨w, hw, hlen.trans (F_mono _ hsize)⟩

theorem hyperplane_of_plane (h : PlaneClosure) : HyperplaneBound :=
  OddPrice.hyperplane_of_closure h level_route (even_of_closure h)

theorem half_bounds (h : PlaneClosure) :
    (EvenBound ∧ OddComponentBound ∧ CeilingBound) ∧
      (SearchBound evenCase floorIndex ∧ SearchBound oddComponent floorIndex ∧
        SearchBound allCases ceilingIndex) :=
  let he := even_of_closure h
  ⟨OddPrice.bounds_of_closure h level_route he, OddPrice.decisions_of_closure h level_route he⟩

end VASS.Ordinary
