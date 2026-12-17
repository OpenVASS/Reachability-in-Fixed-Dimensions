import Proofs.Upper.Geometry.Wall
import Proofs.Upper.Propagation.Scale

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

theorem span_zero {S : Set (Stock d)} {i : Fin d} (h : ∀ y ∈ S, y i = 0)
    (hx : x ∈ Submodule.span ℝ S) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rfl
  | add x y _ _ a b => simp [a,b]
  | smul t x _ a => simp [a]

theorem cone_span_le (H : Space d) : Submodule.span ℝ (cone H) ≤ H :=
  Submodule.span_le.mpr fun _ hx => hx.1

theorem full_point (H : Space d) :
    ∃ (D : Finset (Fin d)) (p : Stock d), p ∈ cone H ∧ Available D p ∧
      Supported D (Submodule.span ℝ (cone H)) ∧
      ∀ i ∉ D, ∀ y ∈ cone H, y i = 0 := by
  classical
  let good (i : Fin d) := ∃ x ∈ cone H, 0 < x i
  let D := Finset.univ.filter good
  have hw (i) : ∃ x ∈ cone H, i ∈ D → 0 < x i := by
    by_cases hi : i ∈ D
    · obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨x,hx,fun _ => he⟩
    · exact ⟨0,⟨H.zero_mem,fun _ => le_rfl⟩,fun h => (hi h).elim⟩
  let u (i : Fin d) := (hw i).choose
  have hu (i) : u i ∈ cone H := (hw i).choose_spec.1
  have he (i) (hi : i ∉ D) (y) (hy : y ∈ cone H) : y i = 0 := by
    exact le_antisymm (le_of_not_gt fun h => hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,h⟩)) (hy.2 i)
  let p := ∑ i, u i
  have hn (j) : 0 ≤ p j := by
    unfold p;rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => (hu i).2 j
  refine ⟨D,p,⟨H.sum_mem (fun i _ => (hu i).1),hn⟩,⟨hn,?_⟩,
    fun y hy i hi => span_zero (he i hi) hy,he⟩
  intro j hj
  unfold p;rw [Finset.sum_apply]
  exact Finset.sum_pos' (fun i _ => (hu i).2 j)
    ⟨j,Finset.mem_univ _,(hw j).choose_spec.2 hj⟩

theorem span_positive (H : Space d) : Positive (Submodule.span ℝ (cone H)) := by
  obtain ⟨D,p,hp,ha,hs,_⟩ := full_point H
  exact ⟨D,p,hs,Submodule.subset_span hp,ha⟩

theorem Positive.difference (h : Positive H) (hx : x ∈ H) :
    ∃ y ∈ cone H, ∃ z ∈ cone H, x = y-z := by
  obtain ⟨D,p,hs,hp,ha⟩ := h
  obtain ⟨t,ht,he⟩ := make_positive hs (fun _ : Unit => p) (fun _ => x)
    (fun _ => ha) (fun _ => hx)
  have hz := H.smul_mem t hp
  exact ⟨t • p + x,⟨H.add_mem hz hx,(he ()).1⟩,t • p,
    ⟨hz,fun i => mul_nonneg ht.le (ha.1 i)⟩,by abel⟩

theorem spanning : Spanning := by
  intro d H
  constructor
  · intro h
    apply le_antisymm (cone_span_le H)
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := h.difference hx
    exact Submodule.sub_mem _ (Submodule.subset_span hy) (Submodule.subset_span hz)
  · intro h
    exact h ▸ span_positive H

end VASS.Linear.Grouping
