import Statements.Planar
import Proofs.Upper.Planar.Join

/-! The planar base is uniform over the ambient physical dimension
and all integer updates. Rank two costs no additional rank level. -/

namespace VASS.Ordinary

namespace Raw

open Plane Bounds

theorem scheme_two : SchemeBase 2 := by
  obtain ⟨a,ha⟩ := shallow_scheme
  obtain ⟨b,hb⟩ := deep_loop
  have h := elementary_start (id : ℕ → ℕ)
  have hB := h.elementary b
  have hM := (h.add hB).elementary a
  obtain ⟨c,hc⟩ := (h.add (.const 1)).mul ((hM.add hB).add (.const 2))
  refine schemes ⟨c,?_⟩
  rintro L d J hd ⟨hl,hv,hs,hw,he⟩ hg
  have hr := (links (x := J.start) (y := J.finish) (G := J.graph) hs).2.2
  have hf : Floors J.graph J.start := by
    intro i hi
    exact floor_of_visit hw he hr (by by_contra h';exact hi (live_iff.mpr h'))
  let B := elementary b L
  have h₁ : ShallowRule J.graph B (elementary a (L+B)) := by
    intro x y w
    exact ha _ _ _ _ B L hd hl hv hg
  have h₂ : DeepRule J.graph B := by
    intro x y w
    exact hb _ _ _ _ L hd hl hv hg
  exact (cover_all h₁ h₂ hw hr hf hl).weaken (hc L)

end Raw

theorem planarIndex_eq : planarIndex = baseIndex 2 := by
  funext d
  unfold planarIndex baseIndex
  omega

theorem planar_rank_witness : PlanarRankWitness := by
  rw [PlanarRankWitness,planarIndex_eq]
  exact (Raw.scheme_implication 2 Raw.scheme_two).1

theorem planar_rank_search : PlanarRankSearch := by
  rw [PlanarRankSearch,planarIndex_eq]
  exact (Raw.scheme_implication 2 Raw.scheme_two).2.1

theorem planar_witness : PlanarWitness := by
  rw [PlanarWitness,planarIndex_eq]
  exact (Raw.scheme_implication 2 Raw.scheme_two).2.2.1

theorem planar_search : PlanarSearch := by
  rw [PlanarSearch,planarIndex_eq]
  exact (Raw.scheme_implication 2 Raw.scheme_two).2.2.2

end VASS.Ordinary
