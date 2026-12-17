import Proofs.Upper.PeakPart.Room
import Proofs.Upper.FixedDirection.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d l z D S P R W T Q H K X r : ℕ} {G : List (Arc d)} {B : Part d}
    {m : Check d → Row d} {f : Check d → List (Arc d)} {s : List (Event d)}
    {a b : List (Check d)} {g : Row d} {i : Fin d}

namespace Part

theorem Actions.legal (ha : B.Actions G H S Q T D m f) (j) (hj : j ∈ B.stops)
    (i : Fin d) (hi : i ∈ B.waiting) : Protected {i} Q (f j) := by
  obtain ⟨U,h,_⟩ := ha.play j hj
  intro u v e i' h'
  obtain rfl := mem_singleton.mp h'
  have hz := h.guard u v e i'
  rw [ha.zero _ hj _ hi,mul_zero,min_self] at hz
  change 0 ≤ (Q : ℤ) + _
  omega

theorem Actions.paid (ha : B.Actions G H S Q T D m f) (a : List (Check d))
    (hl : a ⊆ B.stops) (i : Fin d) (hi : i ∈ B.waiting) :
    Protected {i} (a.length*Q) (a.flatMap f) := by
  induction a with
  | nil =>
    rintro u v e j _
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp e.symm
    simp
  | cons j a ih =>
    obtain ⟨hj,hl⟩ := List.cons_subset.mp hl
    rw [List.length_cons,Nat.succ_mul,add_comm,List.flatMap_cons]
    exact (ha.legal _ hj _ hi).add (ih hl)

theorem Actions.admits (ha : B.Actions G H S Q T D m f) (ht : B.stops.length ≤ S) :
    Admits B.waiting B.old B.script H (S*Q) f := by
  constructor
  · intro u j v he i hi hn
    have hj : j ∈ B.stops := by simp [stops,he]
    obtain ⟨U,h,h'⟩ := ha.play j hj
    have hi' := h' u v he i hi hn
    refine ⟨h.paid.zero i hi',fun a b e j hj => ?_⟩
    obtain rfl := mem_singleton.mp hj
    exact h.paid.legal _ _ e _ hi'
  · intro u v he i hi _ _
    have e : B.stops = marks u ++ marks v := by rw [stops,he,Layer.marks_append]
    have hsub : marks v ⊆ B.stops := by rw [e];exact List.subset_append_right ..
    rw [e,List.length_append] at ht
    exact (ha.paid _ hsub _ hi).mono (Nat.mul_le_mul_right _ (by omega))

/-- Projection changes only control coordinates. Closed actions refer
to the projected checkpoint and need no lifted control labels. -/
theorem project_script {p q : ℕ} {G' : List (Arc d)} {π : ℕ → ℕ}
    (hp : ∀ e ∈ G', projectArc π e ∈ G) (hs : Script G' p s q)
    (hf : ∀ j ∈ marks s, Walk G (π j.pc) (f j) (π j.pc)) :
    ∃ w, Walk G (π p) w (π q) ∧ changes w = changes (executeAt f s) := by
  induction hs with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @edge e v q he _ ih =>
    obtain ⟨w,hw,h⟩ := ih hf
    exact ⟨projectArc π e :: w,.cons (hp e he) hw,congrArg (List.cons e.change) h⟩
  | @stop j v q _ ih =>
    obtain ⟨w,hw,h⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    refine ⟨f j ++ w,(hf j List.mem_cons_self).append hw,?_⟩
    unfold changes at *
    rw [Layer.execute_stop,List.map_append,List.map_append,h]

structure Items (m : Check d → Row d) (f : Check d → List (Arc d))
    (S Q T D : ℕ) (a : List (Check d)) : Prop where
  length : ∀ j ∈ a, (f j).length ≤ T*S^139
  error : ∀ j ∈ a, ∀ i, (effect (f j) i - (T : ℤ)*m j i).natAbs ≤ Q
  guard : ∀ j ∈ a, ∀ u v, f j = u ++ v → ∀ i, min 0 ((T : ℤ)*m j i) ≤ effect u i + Q
  mod : ∀ j ∈ a, ∀ i, (D : ℤ) ∣ effect (f j) i

theorem Actions.items (ha : B.Actions G H S Q T D m f) : Items m f S Q T D B.stops := by
  constructor <;> intro j hj <;> obtain ⟨_,h,_⟩ := ha.play _ hj
  · exact h.length
  · exact h.error
  · exact h.guard
  · exact h.residue

theorem Items.sub (h : Items m f S Q T D a) (hb : b ⊆ a) : Items m f S Q T D b :=
  ⟨fun _ hj => h.length _ (hb hj),fun _ hj => h.error _ (hb hj),
    fun _ hj => h.guard _ (hb hj),fun _ hj => h.mod _ (hb hj)⟩

end Part
end VASS.Ordinary.Raw.Terminal
