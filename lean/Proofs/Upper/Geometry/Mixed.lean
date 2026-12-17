import Proofs.Upper.Geometry.Positive

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

theorem Mixed.active (h : Mixed H f) : Active H f := by
  obtain ⟨x,hx,he⟩ := h.2
  exact ⟨x,hx.1,he.ne'⟩

theorem opposite {D : Finset (Fin d)} (ha : Available D x)
    (hx : x ∈ H) (hy : y ∈ cone H) (f : Price d)
    (hc : ∃ t : ℝ, 0 < t ∧ evaluate f x + t * evaluate f y = 0) :
    ∃ z ∈ wall H f, Available D z := by
  obtain ⟨t,ht,he⟩ := hc
  refine ⟨x + t • y,mem_wall.mpr ⟨H.add_mem hx (H.smul_mem t hy.1),?_⟩,?_,?_⟩
  · rwa [evaluate_add,Visits.eval_scale]
  · exact fun i => add_nonneg (ha.1 i) (mul_nonneg ht.le (hy.2 i))
  · exact fun i hi => add_pos_of_pos_of_nonneg (ha.2 i hi) (mul_nonneg ht.le (hy.2 i))

theorem Mixed.positive (h : Mixed H f) (hp : Positive H) : Positive (wall H f) := by
  obtain ⟨D,x,hs,hx,ha⟩ := hp
  have ht : Supported D (wall H f) := fun _ hv => hs _ (wall_le hv)
  have hg : ∃ z ∈ wall H f, Available D z := by
    rcases lt_trichotomy (evaluate f x) 0 with he | he | he
    · obtain ⟨y,hy,he'⟩ := h.2
      apply opposite ha hx hy f
      exact ⟨-evaluate f x / evaluate f y,div_pos (neg_pos.mpr he) he',
        by rw [div_mul_cancel₀ _ he'.ne',add_neg_cancel]⟩
    · exact ⟨x,mem_wall.mpr ⟨hx,he⟩,ha⟩
    · obtain ⟨y,hy,he'⟩ := h.1
      apply opposite ha hx hy f
      exact ⟨-evaluate f x / evaluate f y,div_pos_of_neg_of_neg (neg_neg_of_pos he) he',
        by rw [div_mul_cancel₀ _ he'.ne,add_neg_cancel]⟩
  obtain ⟨z,hz,hav⟩ := hg
  exact ⟨D,z,ht,hz,hav⟩

theorem mixed_wall : MixedWall := by
  intro d H f hp h
  exact ⟨h.positive hp,by rw [faceSpace,face_cone];exact (spanning _).mp (h.positive hp),
    h.active.dimension_eq⟩

end VASS.Linear.Grouping
