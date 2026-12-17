import Proofs.Upper.FixedDirection.Actions

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t o e : List (Event d)} {f : Check d → List (Arc d)}
variable {S I : Finset (Fin d)} {i : Fin d} {H Q N T R W X : ℕ} {b y : Row d}


def tested (f : Check d → List (Arc d)) (k : ℕ) (s : List (Event d)) :=
  perform tag (offer f) (encode k s)

theorem tested_edge (f : Check d → List (Arc d)) (k : ℕ) (a : Arc d) (s : List (Event d)) :
    tested f k (.edge a::s) = copy k a::tested f k s := by
  simp only [tested,encode,perform_cons,action,tag_copy,Bool.false_eq_true,↓reduceIte,List.nil_append]

theorem tested_stop (f : Check d → List (Arc d)) (k : ℕ) (j : Check d) (s : List (Event d)) :
    tested f k (.stop j::s) =
      debit 0 j :: refund 0 j :: (f j ++ (debit k j :: refund k j :: tested f (k+1) s)) := by
  simp only [tested,encode,perform_cons,action,tag_debit,tag_refund,offer,read_debit,padded,
    Bool.false_eq_true,↓reduceIte,List.nil_append,List.cons_append]

theorem tested_append (f : Check d → List (Arc d)) (k : ℕ) (s t : List (Event d)) :
    tested f k (s ++ t) = tested f k s ++ tested f (k+(marks s).length) t := by
  rw [tested,encode_append,perform_append];rfl

theorem tested_effect (f : Check d → List (Arc d)) (k : ℕ) (s : List (Event d)) :
    effect (tested f k s) = effect (executeAt f s) := by
  induction s generalizing k with
  | nil => rfl
  | cons e s ih =>
    funext i
    cases e with
    | edge a =>
      rw [tested_edge,execute_edge,effect_cons,effect_cons,ih]
      rfl
    | stop j =>
      rw [tested_stop,execute_stop,effect_cons,effect_cons,effect_append,effect_append,
        effect_cons,effect_cons,ih]
      simp [debit,refund]

theorem tested_paid (h : Legal S x (tested f k s)) : ChecksPaid S x s f := by
  rintro u j v rfl i hi
  rw [tested_append,tested_stop] at h
  have hh := (legal_cut h).2
  have ht := (legal_drop hh).start i hi
  rw [Pi.add_apply,Pi.add_apply,tested_effect] at ht
  simp only [debit,Pi.neg_apply] at ht
  omega

theorem strip (h : Legal S x (debit k j::refund k j::w)) : Legal S x w := by
  have ht := legal_drop (legal_drop h)
  apply ht.increase
  intro i _
  simp [debit,refund]

theorem tested_legal (h : Legal S x (tested f k s)) : Legal S x (executeAt f s) := by
  induction s generalizing k x with
  | nil => exact h
  | cons e s ih =>
    cases e with
    | edge a =>
      rw [tested_edge] at h
      rw [execute_edge]
      have hv := ih (legal_drop h)
      exact legal_cons h.start hv
    | stop j =>
      rw [tested_stop] at h
      obtain ⟨hh,ht⟩ := legal_cut (strip h)
      rw [execute_stop]
      exact hh.append (ih (strip ht))

theorem run_actions (hs : Script G p s q) (h : ∀ j ∈ marks s, Walk G j.pc (f j) j.pc) :
    Walk G p (executeAt f s) q := by
  induction hs with
  | nil => exact .nil _
  | edge ha _ ih => exact .cons ha (ih h)
  | @stop j w q _ ih =>
    rw [execute_stop]
    exact (h _ List.mem_cons_self).append (ih fun _ he => h _ (List.mem_cons_of_mem _ he))

theorem tested_meets (h : Meets S I x b R (tested f k s)) :
    ChecksPaid S x s f ∧ Meets S I x b R (executeAt f s) := by
  obtain ⟨hl,hb,ht⟩ := h
  rw [tested_effect] at hb ht
  exact ⟨tested_paid hl,tested_legal hl,hb,ht⟩

end VASS.Ordinary.Travel.Layer
