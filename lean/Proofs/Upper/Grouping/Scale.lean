import Statements.Grouping
import Proofs.Upper.Geometry.Mixed
import Proofs.Upper.Geometry.Facet

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g b : Price d} {x y : Stock d}

variable {s : ℕ} {C : Finset (Stock d)} {Z : Fin s → Set (Stock d)}
    {r : Fin s → Price d} {i j k : Fin s} {S : Finset (Fin s)}

theorem Aligned.refl (H : Space d) (f : Price d) : Aligned H f f :=
  ⟨1,zero_lt_one,fun _ _ => (one_mul _).symm⟩

theorem Aligned.symm (h : Aligned H f g) : Aligned H g f := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t⁻¹,inv_pos.mpr ht,fun x hx => by rw [he x hx,inv_mul_cancel_left₀ ht.ne']⟩

theorem Aligned.trans (h : Aligned H f g) (h' : Aligned H g b) : Aligned H f b := by
  obtain ⟨t,ht,he⟩ := h
  obtain ⟨u,hu,he'⟩ := h'
  exact ⟨u*t,mul_pos hu ht,fun x hx => by rw [he' x hx,he x hx,mul_assoc]⟩

theorem Aligned.wall_eq (h : Aligned H f g) : wall H f = wall H g := by
  obtain ⟨t,ht,he⟩ := h
  ext x
  rw [mem_wall,mem_wall]
  exact and_congr_right fun hx => by rw [he x hx,mul_eq_zero,or_iff_right ht.ne']

theorem Aligned.face_eq (h : Aligned H f g) : face H f = face H g := by
  rw [face_cone,face_cone,h.wall_eq]

theorem Aligned.above (h : Aligned H f g) (hf : Above H f) : Above H g := by
  obtain ⟨t,ht,he⟩ := h
  intro x hx;rw [he x hx.1]
  exact mul_nonneg ht.le (hf _ hx)

theorem Aligned.below (h : Aligned H f g) (hf : Below H f) : Below H g := by
  obtain ⟨t,ht,he⟩ := h
  intro x hx;rw [he x hx.1]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (hf _ hx)

theorem proportional (ha : Active H f) (hb : Active H g) (hw : wall H f = wall H g) :
    ∃ t, t ≠ 0 ∧ Scale H f g t := by
  obtain ⟨x,hx,he⟩ := ha
  have h (y : Stock d) (hy : y ∈ H) : evaluate g y = evaluate g x / evaluate f x * evaluate f y := by
    have hm := scaled_diff f x y hx hy
    rw [hw] at hm
    have ht := (mem_wall.mp hm).2
    rw [evaluate_sub,Visits.eval_scale,Visits.eval_scale,sub_eq_zero] at ht
    rw [div_mul_eq_mul_div,eq_div_iff he,mul_comm,ht,mul_comm]
  refine ⟨_,?_,h⟩
  intro ht
  obtain ⟨y,hy,hn⟩ := hb
  exact hn (by rw [h y hy,ht,zero_mul])

theorem Active.cone (ha : Active H f) (hp : Positive H) : ∃ v ∈ cone H, evaluate f v ≠ 0 := by
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨y,hy,z,hz,rfl⟩ := hp.difference hx
  rw [evaluate_sub] at he
  by_cases h : evaluate f y = 0
  · exact ⟨z,hz,fun e => he (by rw [h,e,sub_zero])⟩
  · exact ⟨y,hy,h⟩

end VASS.Linear.Grouping
