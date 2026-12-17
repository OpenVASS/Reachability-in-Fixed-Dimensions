import Statements.Geometry
import Proofs.Upper.WalkPrices.Drop

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

theorem wall_eq (H : Space d) (f : Price d) :
    wall H f = Ordinary.Journey.silent H f := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ hx => hx
  · exact fun _ hx => Submodule.subset_span hx

theorem mem_wall : x ∈ wall H f ↔ x ∈ H ∧ evaluate f x = 0 := by
  rw [wall_eq];rfl

theorem wall_le : wall H f ≤ H := fun _ h => (mem_wall.mp h).1

theorem Active.wall_lt (h : Active H f) : wall H f < H := by
  rw [wall_eq];exact Ordinary.Journey.silent_lt h

theorem face_le : faceSpace H f ≤ wall H f :=
  Submodule.span_le.mpr fun _ h => mem_wall.mpr ⟨h.1.1,h.2⟩

theorem face_cone : face H f = cone (wall H f) := by
  ext x
  exact ⟨fun h => ⟨mem_wall.mpr ⟨h.1.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨(mem_wall.mp h.1).1,h.2⟩,(mem_wall.mp h.1).2⟩⟩

theorem dim_le (h : H ≤ K) : dimension H ≤ dimension K := Submodule.finrank_mono h

theorem dim_lt (h : H < K) : dimension H < dimension K :=
  Submodule.finrank_lt_finrank_of_lt h

theorem equal_space (h : H ≤ K) (he : dimension K ≤ dimension H) : H = K :=
  Submodule.eq_of_le_of_finrank_le h he

theorem scaled_diff (f : Price d) (x y : Stock d) (hx : x ∈ H) (hy : y ∈ H) :
    evaluate f x • y - evaluate f y • x ∈ wall H f := by
  refine mem_wall.mpr ⟨H.sub_mem (H.smul_mem _ hy) (H.smul_mem _ hx),?_⟩
  rw [evaluate_sub,Visits.eval_scale,Visits.eval_scale,mul_comm,sub_self]

theorem Active.dimension_eq (h : Active H f) :
    dimension (wall H f) + 1 = dimension H := by
  have hlt := dim_lt h.wall_lt
  obtain ⟨v,hv,he⟩ := h
  have hv' : v ≠ 0 := fun e => he (by rw [e,evaluate_zero])
  let L := Submodule.span ℝ ({v} : Set (Stock d))
  have hle : H ≤ wall H f ⊔ L := by
    intro x hx
    let t := evaluate f x / evaluate f v
    have ht : t • v ∈ L := Submodule.mem_span_singleton.mpr ⟨t,rfl⟩
    have hm : x - t • v ∈ wall H f := by
      refine mem_wall.mpr ⟨H.sub_mem hx (H.smul_mem t hv),?_⟩
      rw [evaluate_sub,Visits.eval_scale,div_mul_cancel₀ _ he,sub_self]
    exact Submodule.mem_sup.mpr ⟨_,hm,_,ht,sub_add_cancel _ _⟩
  have hdim : dimension H ≤ dimension (wall H f ⊔ L) := dim_le hle
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (wall H f) L
  have h₁ : Module.finrank ℝ L = 1 := finrank_span_singleton hv'
  unfold dimension at *
  omega

theorem Active.full_face (h : Active H f)
    (he : dimension (faceSpace H f) + 1 = dimension H) :
    faceSpace H f = wall H f := by
  have := h.dimension_eq
  exact equal_space face_le (by omega)

end VASS.Linear.Grouping
