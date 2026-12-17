import Proofs.Upper.Geometry.Positive

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

theorem shift_cone {D : Finset (Fin d)} (hy : y ∈ H) (ha : Available D y)
    (hx : x ∈ H) (hz : ∀ i ∉ D, x i = 0) :
    ∃ t : ℝ, t • y + x ∈ cone H := by
  let K := Submodule.span ℝ ({x} : Set (Stock d))
  have hs : Supported D K := by
    intro v hv i hi
    exact span_zero (S := {x}) (by rintro u (rfl : u = x);exact hz i hi) hv
  have hm : x ∈ K := Submodule.subset_span (Set.mem_singleton x)
  obtain ⟨t,_,ht⟩ := make_positive hs (fun _ : Unit => y) (fun _ => x)
    (fun _ => ha) (fun _ => hm)
  exact ⟨t,H.add_mem (H.smul_mem _ hy) hx,(ht ()).1⟩

theorem supported_zero {D : Finset (Fin d)} (hy : y ∈ face H f) (ha : Available D y)
    (hf : Above H f ∨ Below H f) (hx : x ∈ H) (hz : ∀ i ∉ D, x i = 0) :
    x ∈ faceSpace H f := by
  obtain ⟨t,ht⟩ := shift_cone hy.1.1 ha hx hz
  obtain ⟨r,hr⟩ := shift_cone hy.1.1 ha (H.neg_mem hx) (by
    intro i hi;simp [hz i hi])
  have e : evaluate f (t • y + x) = 0 := by
    have e' : evaluate f (r • y + -x) = -evaluate f x := by
      rw [← sub_eq_add_neg,evaluate_sub,Visits.eval_scale,hy.2,mul_zero,zero_sub]
    have e'' : evaluate f (t • y + x) = evaluate f x := by
      rw [evaluate_add,Visits.eval_scale,hy.2,mul_zero,zero_add]
    rcases hf with h | h <;> linarith [h _ ht,h _ hr,e',e'']
  have hw : t • y + x ∈ faceSpace H f :=
    Submodule.subset_span (show _ ∈ face H f from ⟨ht,e⟩)
  have hv := (faceSpace H f).sub_mem hw ((faceSpace H f).smul_mem t (Submodule.subset_span hy))
  rwa [add_comm,add_sub_cancel_right] at hv

theorem zero_face : ZeroFace := by
  intro d H f hf
  constructor
  · unfold faceSpace;rw [face_cone];exact span_positive _
  · intro v
    constructor
    · intro hv
      exact ⟨wall_le (face_le hv),fun _ h => span_zero h hv⟩
    · rintro ⟨hv,hz⟩
      obtain ⟨D,y,hy,ha,_,hd⟩ := full_point (wall H f)
      rw [← face_cone] at hy hd
      exact supported_zero hy ha hf hv (fun i hi => hz i (hd i hi))

end VASS.Linear.Grouping
