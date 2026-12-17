import Proofs.Upper.PeakPart.Actions

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d l z D S P R W T Q H K X r : ℕ} {G : List (Arc d)} {B : Part d}
    {m : Check d → Row d} {f : Check d → List (Arc d)} {s : List (Event d)}
    {a b : List (Check d)} {g : Row d} {i : Fin d}

namespace Part

theorem move_cons (j : Check d) (a : List (Check d)) (m : Check d → Row d) (i : Fin d) :
    movement m (j :: a) i = m j i + movement m a i := rfl

theorem nonpositive {u : ℤ} (h : Lower m a i u) : u ≤ 0 := h [] a rfl

theorem lower_tail {j : Check d} {u : ℤ} (h : Lower m (j::a) i u) :
    Lower m a i (u-m j i) := by
  rintro b c rfl
  have he := h (j::b) c rfl
  rw [move_cons] at he
  omega

theorem Items.control (h : Items m f S Q T D (marks s)) (i : Fin d)
    (b : ℤ) (hb : Lower m (marks s) i b) (u v) (e : executeAt f s = u ++ v) :
    (T : ℤ)*b ≤ effect u i + (↑(effort (bare s) + (marks s).length*Q) : ℤ) := by
  have hn : (T : ℤ)*b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (nonpositive hb)
  induction s generalizing b u v with
  | nil =>
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp e.symm
    rw [effect_nil]
    omega
  | cons j s ih =>
    cases j with
    | edge a =>
      rw [Layer.execute_edge] at e
      rw [Layer.bare_edge,effort_cons,Layer.marks_edge]
      cases u with
      | nil => rw [effect_nil];omega
      | cons c u =>
        obtain ⟨rfl,ee⟩ := List.cons.inj e
        rw [effect_cons]
        have he := ih h b hb u v ee hn
        have hz := effect_effort [a] i
        simp only [effect_cons,effect_nil,add_zero,effort_cons,effort_nil] at hz
        omega
    | stop j =>
      rw [Layer.execute_stop] at e
      rw [Layer.marks_stop] at h hb
      rw [Layer.bare_stop,Layer.marks_stop,List.length_cons,Nat.succ_mul]
      have hh := lower_tail hb
      have ht := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg T) (nonpositive hh)
      rcases List.append_eq_append_iff.mp e with ⟨t,rfl,he⟩|⟨t,he,_⟩
      · have hk := ih (h.sub (List.subset_cons_of_subset _ (List.Subset.refl _))) _ hh t v he ht
        have hz := h.error _ List.mem_cons_self i
        rw [effect_append]
        rw [mul_sub] at hk
        omega
      · have hz := h.guard _ List.mem_cons_self u t he i
        rw [mul_sub] at ht
        omega

theorem Items.meter (h : Items m f S Q T D (marks s)) (i : Fin d) :
    (effect (executeAt f s) i - effect (bare s) i -
      (T : ℤ)*movement m (marks s) i).natAbs ≤ (marks s).length*Q := by
  induction s with
  | nil => simp [bare,executeAt,movement]
  | cons e s ih =>
    cases e with
    | edge a =>
      rw [Layer.execute_edge,Layer.bare_edge,Layer.marks_edge,effect_cons,effect_cons,
        add_sub_add_left_eq_sub]
      exact ih h
    | stop j =>
      rw [Layer.marks_stop] at h
      have ht := ih (h.sub (List.subset_cons_of_subset _ (List.Subset.refl _)))
      have hz := h.error _ List.mem_cons_self i
      rw [Layer.execute_stop,Layer.bare_stop,Layer.marks_stop,effect_append,move_cons,
        mul_add,List.length_cons,Nat.succ_mul]
      omega

theorem Items.cost (h : Items m f S Q T D (marks s)) :
    (executeAt f s).length ≤ effort (bare s) + (marks s).length*(T*S^139) := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons e s ih =>
    cases e with
    | edge a =>
      rw [Layer.execute_edge,Layer.bare_edge,Layer.marks_edge,effort_cons,List.length_cons,toll]
      have := ih h
      omega
    | stop j =>
      rw [Layer.marks_stop] at h
      have ht := ih (h.sub (List.subset_cons_of_subset _ (List.Subset.refl _)))
      have hz := h.length _ List.mem_cons_self
      rw [Layer.execute_stop,Layer.bare_stop,Layer.marks_stop,List.length_append,List.length_cons,
        Nat.succ_mul]
      omega

theorem Items.residue (h : Items m f S Q T D (marks s)) (i : Fin d) :
    (D : ℤ) ∣ effect (executeAt f s) i - effect (bare s) i := by
  induction s with
  | nil => simp [bare,executeAt]
  | cons e s ih =>
    cases e with
    | edge a =>
      rw [Layer.execute_edge,Layer.bare_edge,effect_cons,effect_cons,add_sub_add_left_eq_sub]
      exact ih h
    | stop j =>
      rw [Layer.marks_stop] at h
      rw [Layer.execute_stop,Layer.bare_stop,effect_append,add_sub_assoc]
      exact dvd_add (h.mod _ List.mem_cons_self i)
        (ih (h.sub (List.subset_cons_of_subset _ (List.Subset.refl _))))

end Part
end VASS.Ordinary.Raw.Terminal
