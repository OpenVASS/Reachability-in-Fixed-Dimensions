import Statements.Buffered
import Proofs.Upper.Euler.Copies
import Proofs.Upper.Box.Weights
import Proofs.Upper.Depth.Reverse

namespace VASS.Ordinary

variable {d p q r n m V : ℕ} {G P Q t u v w g : List (Arc d)} {a : Arc d}
    {S : Finset (Fin d)} {x y : Row d}

theorem Legal.start (h : Legal S x w) (i : Fin d) (hi : i ∈ S) : 0 ≤ x i := by
  simpa using h [] w rfl i hi

theorem Legal.finish (h : Legal S x w) (i : Fin d) (hi : i ∈ S) : 0 ≤ x i + effect w i :=
  h w [] (List.append_nil _).symm i hi

theorem Legal.increase (h : Legal S x w) (hx : ∀ i ∈ S, x i ≤ y i) : Legal S y w :=
  fun _ _ e i hi => (h _ _ e i hi).trans (add_le_add (hx _ hi) le_rfl)

theorem Legal.append (h : Legal S x u) (g : Legal S (x + effect u) v) :
    Legal S x (u ++ v) := by
  intro a b he i hi
  rcases List.append_eq_append_iff.mp he with ⟨t,ht,hv⟩ | ⟨t,ht,_⟩
  · rw [ht,effect_append,← add_assoc]
    exact g t _ hv i hi
  · exact h _ _ ht i hi

theorem Legal.reverse (h : Legal S x w) : Legal S (x + effect w) (back w) := by
  intro a b he i hi
  have h' : w = back b ++ back a := by rw [← back_append,← he,back_back]
  have := h _ _ h' i hi
  rw [Pi.add_apply,h',effect_append,effect_back a]
  omega

theorem Legal.copies (h : Legal S x w) (hg : ∀ i ∈ S, 0 ≤ effect w i) (n : ℕ) :
    Legal S x (Ordinary.copies w n) := by
  induction n with
  | zero =>
    intro _ _ he i hi
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
    simpa using h.start _ hi
  | succ n ih =>
    rw [copies_succ]
    exact h.append (ih.increase fun i hi => le_add_of_nonneg_right (hg _ hi))

theorem back_copies (w : List (Arc d)) (n : ℕ) : back (copies w n) = copies (back w) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies_succ,back_append,ih,copies,copies,List.replicate_succ',List.flatten_append]
    simp

theorem Legal.by_length (hu : w ⊆ G) (hv : BoundUpdates G V)
    (hx : ∀ i ∈ S, (V * w.length : ℕ) ≤ x i) : Legal S x w := by
  rintro u v rfl i hi
  have h := effect_bound (List.append_subset.mp hu).1 i V (fun a ha => hv a ha i)
  have h' := hx i hi
  rw [List.length_append,mul_add,Nat.mul_comm V u.length] at h'
  omega

theorem Restores.append (h : Restores S u) (g : Restores S v) : Restores S (u ++ v) := by
  intro i hi
  rw [effect_append,h _ hi,g _ hi,add_zero]

theorem Restores.copies (h : Restores S w) (n : ℕ) : Restores S (Ordinary.copies w n) := by
  intro i hi
  rw [effect_copies,h _ hi,mul_zero]

theorem Restores.perm (h : Restores S w) (e : w.Perm u) : Restores S u := by
  intro i hi
  rw [← effect_perm e,h _ hi]

end VASS.Ordinary
