import Statements.FaceCut
import Proofs.Upper.RetainStock.Account

/-! The first marked cut is taken strictly before the final boundary.
A mark at entry is already visible and requires no split. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem BeforeFace.nil : BeforeFace V T β x [] := by
  intro u v e hv
  exact (hv (List.append_eq_nil_iff.mp e.symm).2).elim

theorem BeforeFace.cons (h : BeforeFace V T β (x+y) p) (hx : ∀ S, ¬ LowFace V T S x β) :
    BeforeFace V T β x (y::p) := by
  intro u v e hv
  cases u with
  | nil => simpa using hx
  | cons z u =>
    obtain ⟨rfl,hu⟩ := List.cons.inj e
    rw [List.sum_cons,← add_assoc]
    exact h u v hu hv

theorem first_mark (V : Space d) (T : Finset (Fin d)) (β : ℝ) (x : Stock d)
    (p : List (Stock d)) :
    BeforeFace V T β x p ∨ ∃ u v, p=u++v ∧ v ≠ [] ∧ BeforeFace V T β x u ∧
      ∃ S, LowFace V T S (x+u.sum) β := by
  induction p generalizing x with
  | nil => exact .inl .nil
  | cons y p ih =>
    by_cases hx : ∃ S, LowFace V T S x β
    · exact .inr ⟨[],y::p,rfl,List.cons_ne_nil _ _,.nil,by simpa using hx⟩
    have hn : ∀ S, ¬ LowFace V T S x β := not_exists.mp hx
    rcases ih (x+y) with h|⟨u,v,he,hv,hu,hm⟩
    · exact .inl (h.cons hn)
    exact .inr ⟨y::u,v,by rw [he,List.cons_append],hv,hu.cons hn,
      by rwa [List.sum_cons,← add_assoc]⟩

theorem Exposed.nil : Exposed V T β x ([] : List (Visit d P)) := by
  intro us D vs e
  simp at e

theorem Exposed.cons (h : Exposed V T β (x+D.moves.sum) ds)
    (hd : (∃ S, LowFace V T S x β) ∨ BeforeFace V T β x D.moves) :
    Exposed V T β x (D::ds) := by
  intro us C vs he
  cases us with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    simpa using hd
  | cons B us =>
    obtain ⟨rfl,hb⟩ := List.cons.inj he
    rw [moves_cons,List.sum_append,← add_assoc]
    exact h us C vs hb

theorem Exposed.append (h : Exposed V T β x cs)
    (g : Exposed V T β (x+(moves cs).sum) ds) :
    Exposed V T β x (cs++ds) := by
  induction cs generalizing x with
  | nil => simpa using g
  | cons C cs ih =>
    rw [moves_cons,List.sum_append,← add_assoc] at g
    apply Exposed.cons
    · refine ih ?_ g
      intro us D vs he
      simpa only [moves_cons,List.sum_append,← add_assoc] using
        h (C::us) D vs (by rw [he,List.cons_append])
    simpa using h [] C cs rfl

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
