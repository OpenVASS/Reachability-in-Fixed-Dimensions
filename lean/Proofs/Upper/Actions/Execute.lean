import Proofs.Upper.Actions.Cut

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}
variable {tag : Arc d → Bool} {f : Arc d → List (Arc d)} {Q : ℕ}


def action (tag : Arc d → Bool) (f : Arc d → List (Arc d)) (a : Arc d) :=
  if tag a then f a else []

@[simp] theorem perform_append (tag : Arc d → Bool) (f : Arc d → List (Arc d))
    (u v : List (Arc d)) :
    perform tag f (u ++ v) = perform tag f u ++ perform tag f v := by simp [perform]

theorem perform_cons (tag : Arc d → Bool) (f : Arc d → List (Arc d))
    (a : Arc d) (w : List (Arc d)) :
    perform tag f (a::w) = action tag f a ++ (a::perform tag f w) := by
  cases he : tag a <;> simp [perform,action,he]

theorem insertions_cons (tag : Arc d → Bool) (f : Arc d → List (Arc d))
    (a : Arc d) (w : List (Arc d)) :
    insertions tag f (a::w) = action tag f a ++ insertions tag f w := by
  cases he : tag a <;> simp [insertions,action,he]

theorem effect_perform (tag : Arc d → Bool) (f : Arc d → List (Arc d))
    (w : List (Arc d)) (i : Fin d) :
    effect (perform tag f w) i = effect w i + effect (insertions tag f w) i := by
  induction w with
  | nil => simp [perform,insertions]
  | cons a w ih =>
    rw [perform_cons,effect_append,effect_cons,ih,insertions_cons,effect_append,effect_cons]
    omega

theorem legal_cons (ha : ∀ i ∈ S, 0 ≤ x i) (hw : Legal S (x + a.change) w) :
    Legal S x (a::w) := by
  rintro (_|⟨b,u⟩) v e i hi
  · simpa using ha _ hi
  · obtain ⟨rfl,hv⟩ := List.cons.inj e
    rw [effect_cons,← add_assoc]
    exact hw _ _ hv i hi

theorem legal_drop (h : Legal S x (a::w)) : Legal S (x + a.change) w := by
  rintro u v rfl i hi
  rw [Pi.add_apply,add_assoc,← effect_cons]
  exact h (a::u) v rfl i hi

theorem legal_merge (h : Legal S x w) (he : Legal S y (insertions tag f w)) :
    Legal S (x+y) (perform tag f w) := by
  induction w generalizing x y with
  | nil =>
    exact h.increase fun i hi => le_add_of_nonneg_right (he.start i hi)
  | cons a w ih =>
    rw [perform_cons]
    rw [insertions_cons] at he
    obtain ⟨ha,hv⟩ := legal_cut he
    have hi := ih (legal_drop h) hv
    apply Legal.append (ha.increase (y := x+y) (fun i hi => le_add_of_nonneg_left (h.start _ hi)))
    apply legal_cons
    · intro i hi
      simp only [Pi.add_apply]
      have := ha.finish i hi
      have := h.start i hi
      omega
    · apply hi.increase
      intro i _
      simp only [Pi.add_apply]
      omega

end VASS.Ordinary.Travel
