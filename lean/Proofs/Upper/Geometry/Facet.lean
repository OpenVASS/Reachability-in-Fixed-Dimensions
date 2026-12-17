import Proofs.Upper.Geometry.Face

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

theorem weak_coordinate (hf : Above H f ∨ Below H f) (hx : x ∈ H) (he : evaluate f x ≠ 0) :
    ∃ i, Vanishes H f i ∧ x i ≠ 0 := by
  by_contra! hn
  have hv := ((zero_face H f hf).2 x).mpr ⟨hx,hn⟩
  exact he (mem_wall.mp (face_le hv)).2

theorem facet : Facet := by
  intro d H f ha hf hdim
  have hw := ha.full_face hdim
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨i,hi,hxi⟩ := weak_coordinate hf hx he
  let t := evaluate f x / x i
  have ht : t ≠ 0 := div_ne_zero he hxi
  have h (v : Stock d) (hv : v ∈ H) : evaluate f v = t * v i := by
    have hm := scaled_diff f x v hx hv
    rw [← hw] at hm
    have hb := ((zero_face H f hf).2 _).mp hm |>.2 i hi
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at hb
    unfold t;rw [div_mul_eq_mul_div,eq_div_iff hxi]
    exact hb.symm
  refine ⟨i,t,ht,hi,h,fun v => ?_⟩
  rw [mem_wall]
  exact and_congr_right fun hv => by rw [h v hv,mul_eq_zero,or_iff_right ht]

end VASS.Linear.Grouping
