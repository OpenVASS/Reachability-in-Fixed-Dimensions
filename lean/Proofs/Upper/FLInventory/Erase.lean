import Statements.FLInventory

namespace VASS.Ordinary.Travel.Pricing.Inventory

variable {d L p r : ℕ} {J H : Type} {G w : List (Arc d)} {S : Finset (Fin d)}
    {x : Config d} {y : List (Arc (d+1))} {Q : Query d J} {E : H → Arc d → ℤ}

@[simp] theorem lower_liftArc (e : Arc d) : lower (liftArc e) = e := by
  cases e
  simp [lower, liftArc]

@[simp] theorem erase_append (y z : List (Arc (d+1))) :
    erase (y ++ z) = erase y ++ erase z := by
  simp [erase]

@[simp] theorem erase_lift (w : List (Arc d)) : erase (w.map liftArc) = w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [List.map_cons]
    have he : (liftArc e).change 0 = 0 := by simp [liftArc]
    simpa [erase, he] using congrArg (List.cons e) ih

theorem erase_length (y : List (Arc (d+1))) : (erase y).length ≤ y.length := by
  unfold erase
  exact List.length_filterMap_le _ _

theorem reading_lift (f : Arc d → ℤ) (y : List (Arc (d+1))) :
    reading (lift f) y = reading f (erase y) := by
  induction y with
  | nil => rfl
  | cons e y ih =>
    unfold reading erase at *
    by_cases he : e.change 0 = 0 <;> simp [he, lift, ih]

theorem erase_copies (y : List (Arc (d+1))) (r : ℕ) :
    erase (copies y r) = copies (erase y) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [copies, List.replicate_succ, List.flatten_cons, erase_append] at *
    rw [ih]

theorem erase_substitute (y z w : List (Arc (d+1))) (r : ℕ)
    (hp : (y ++ z).Perm (copies w r)) :
    (erase y ++ erase z).Perm (copies (erase w) r) := by
  rw [← erase_append, ← erase_copies]
  exact hp.filterMap _

theorem erase_split (y : List (Arc (d+1))) (u v : List (Arc d)) (h : erase y = u ++ v) :
    ∃ a b, y = a ++ b ∧ erase a = u ∧ erase b = v := by
  induction y generalizing u with
  | nil =>
    have he : u = [] ∧ v = [] := List.append_eq_nil_iff.mp h.symm
    exact ⟨[], [], rfl, he.1.symm, he.2.symm⟩
  | cons e y ih =>
    cases u with
    | nil => exact ⟨[], e::y, rfl, rfl, h⟩
    | cons a u =>
      by_cases he : e.change 0 = 0
      · have hx : lower e :: erase y = a :: (u ++ v) := by
          simpa [erase, he] using h
        obtain ⟨hh, ht⟩ := List.cons.inj hx
        obtain ⟨l, r, hl, hu, hv⟩ := ih u ht
        exact ⟨e::l, r, by simp [hl], by simpa [erase, he, hh] using congrArg (List.cons a) hu, hv⟩
      · have hx : erase y = (a::u) ++ v := by simpa [erase, he] using h
        obtain ⟨l, r, hl, hu, hv⟩ := ih _ hx
        exact ⟨e::l, r, by simp [hl], by simpa [erase, he] using hu, hv⟩

end VASS.Ordinary.Travel.Pricing.Inventory
