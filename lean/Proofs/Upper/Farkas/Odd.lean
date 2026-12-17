import Proofs.Upper.Farkas.Hyperplane
import Proofs.Upper.Eliminate.Odd

/-! The even-rank route theorem would include physical odd-width
graphs with a common annihilating row. Isolate just that obligation. -/

namespace VASS.Ordinary

theorem HyperplaneBound.priced (h : HyperplaneBound) : WitnessBound oddPrice floorIndex := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := price_reduction
  obtain ⟨c,hc⟩ := (Price.basic.elementary b).elementary a
  refine ⟨c,?_⟩
  rintro d A ⟨hd,ho,hp⟩ hr
  obtain ⟨H,hh,hs,he,hl⟩ := hb A hp
  have hw := ha d H ⟨hd,ho,hh⟩ (he.mpr hr)
  exact ((hl _).mp hw).mono (F_mono _ ((elementary_mono a hs).trans (hc _)))

theorem HyperplaneBound.search_priced (h : HyperplaneBound) : SearchBound oddPrice floorIndex := by
  apply WitnessBound.search h.priced
  rintro d A ⟨hd,ho,_⟩
  have := A.width_le
  unfold floorIndex
  omega

theorem Instance.extend_hyperplane {d : ℕ} (A : Instance d) : Hyperplane A.extend.graph := by
  refine ⟨Eliminate.unit 0,⟨0,by simp [Eliminate.unit]⟩,fun p w hw => ?_⟩
  rw [cost,Eliminate.pair_unit]
  have h : ∀ a ∈ A.extend.graph, (a.change 0).natAbs ≤ 0 := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    simp [Arc.extend]
  have he := effect_bound hw.subset 0 0 h
  rw [Nat.mul_zero] at he
  omega

theorem HyperplaneBound.even (h : HyperplaneBound) : EvenBound := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c+4,?_⟩
  rintro d A ⟨hd,he⟩ hr
  have hw := hc (d+1) A.extend ⟨by omega,by omega,A.extend_hyperplane⟩
    (A.extend_reachable.mpr hr)
  have hs : A.extend.size ≤ 3*A.size+3 := by
    rw [A.size_extend]
    have := A.count_le
    omega
  rw [show floorIndex (d+1) = floorIndex d by unfold floorIndex;omega] at hw
  exact ((A.extend_short _).mp hw).mono (F_mono _ (elementary_pad hs c))

theorem HyperplaneBound.ceiling (h : HyperplaneBound) : CeilingBound := h.even.ceiling

end VASS.Ordinary
