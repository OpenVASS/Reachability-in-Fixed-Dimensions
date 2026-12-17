import Proofs.Upper.HighTravel.Visit

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {f g₁ g₂ : Row d}

variable {o e e' z' : Config d}

theorem height_ge (d L V X : ℕ) : X ≤ height d L V X :=
  stages_mono d L V X (Nat.zero_le _)

theorem route_ge (d L V X n : ℕ) : X ≤ routeHeight d L V X n := by
  induction n generalizing X with
  | zero => exact le_rfl
  | succ n ih =>
    exact (height_ge d L V X).trans ((Nat.le_add_right _ V).trans (ih _))

theorem route_mono (d L V X : ℕ) : Monotone (routeHeight d L V X) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing X with
  | zero => exact route_ge _ _ _ _ 1
  | succ n ih =>
    exact ih (height d L V X + V)

theorem Below.mono (h : Below S x w A) (hs : U ⊆ S) (ha : A ≤ B) :
    Below U x w B :=
  fun _ _ e _ hi => (h _ _ e _ (hs hi)).trans (Int.ofNat_le.mpr ha)

theorem Below.change (h : Below S x w A) (hx : ∀ i ∈ S, x i = y i) :
    Below S y w A := by
  intro u v e i hi
  rw [← hx i hi]
  exact h _ _ e _ hi

theorem Below.next (h : Below S (stocks o) w A)
    (hr : Run H o w e') (hg : a.Fires e' z') (hv : ∀ i, (a.change i).natAbs ≤ V)
    (i : Fin d) (hi : i ∈ S) : stocks z' i ≤ ((A+V : ℕ) : ℤ) := by
  have he := h w [] (List.append_nil _).symm i hi
  rw [stocks,← hr.effect_eq] at he
  rw [stocks,hg.2.2]
  have := hv i
  omega

theorem Below.across (h : Below S (stocks o) w A) (hr : Run H o w e)
    (hg : a.Fires e z') (ht : Below S (stocks z') u B) (ha : A ≤ B) :
    Below S (stocks o) (w ++ a::u) B := by
  have hu : Below S (stocks e) (a::u) B := by
    intro v t he i hi
    cases v with
    | nil =>
      have h₁ := h w [] (List.append_nil _).symm i hi
      rw [stocks,← hr.effect_eq] at h₁
      rw [stocks,effect_nil]
      omega
    | cons b v =>
      obtain ⟨rfl,hv⟩ := List.cons.inj he
      rw [stocks,effect_cons,← add_assoc,← hg.2.2]
      exact ht _ _ hv i hi
  intro l t he i hi
  rcases List.append_eq_append_iff.mp he with ⟨s,hs,hv⟩|⟨s,hs,_⟩
  · rw [hs,effect_append,← add_assoc,stocks,← hr.effect_eq]
    exact hu _ _ hv i hi
  · exact (h _ _ hs i hi).trans (Int.ofNat_le.mpr ha)

end VASS.Ordinary.Travel
