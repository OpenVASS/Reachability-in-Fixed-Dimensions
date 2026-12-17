import Statements.MixedEdit

/-! Compare weights occurrence by occurrence, even with repeated labels. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

open Linear

variable {d h l L K n r m k : ℕ} {α : Type} {F : α → Journey d} {B : Fin n → Journey d}
  {s u v : Chain d} {t : Tree d α} {A : Head.Series d h} {x y z : Stocking d}

variable {a : α} {f g : α → ℕ}

theorem weight_low (w : α → ℕ) (s : Chain d) : (low s).weight w = 0 := rfl

theorem weight_high (w : α → ℕ) (a : α) :
    (high (d := d) a).weight w = w a := by
  simp [weight,items]

theorem weight_join (w : α → ℕ) (v u : Tree d α) :
    (v.join u).weight w = v.weight w + u.weight w := by
  simp [weight,items]

theorem weight_le (h : ∀ x ∈ t.items, f x ≤ g x) : t.weight f ≤ t.weight g := by
  induction t with
  | low => exact le_rfl
  | high a =>
    rw [weight_high,weight_high]
    exact h a List.mem_cons_self
  | join v u ih jh =>
    rw [weight_join,weight_join]
    rw [items] at h
    exact Nat.add_le_add (ih (fun x hx => h x (List.mem_append_left _ hx)))
      (jh (fun x hx => h x (List.mem_append_right _ hx)))

theorem weight_lt (h : ∀ x ∈ t.items, f x ≤ g x) (ha : a ∈ t.items) (hlt : f a < g a) :
    t.weight f < t.weight g := by
  induction t with
  | low => exact False.elim (List.not_mem_nil ha)
  | high b =>
    obtain rfl := List.mem_singleton.mp ha
    simpa [weight_high] using hlt
  | join v u ih jh =>
    rw [weight_join,weight_join]
    rw [items] at h ha
    have hv : ∀ x ∈ v.items, f x ≤ g x := fun x hx => h x (List.mem_append_left _ hx)
    have hu : ∀ x ∈ u.items, f x ≤ g x := fun x hx => h x (List.mem_append_right _ hx)
    rcases List.mem_append.mp ha with he|he
    · exact Nat.add_lt_add_of_lt_of_le (ih hv he) (weight_le hu)
    · exact Nat.add_lt_add_of_le_of_lt (weight_le hv) (jh hu he)

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
