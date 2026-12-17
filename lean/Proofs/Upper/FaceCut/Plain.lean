import Proofs.Upper.FaceCut.Inherit

/-! If the new visit openings have no marks, neither does any proper
prefix of the full movement word. A marked final cut is harmless. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem BeforeFace.append (h : BeforeFace V T β x p)
    (g : BeforeFace V T β (x+p.sum) q) : BeforeFace V T β x (p++q) := by
  intro u v e hv
  rcases List.append_eq_append_iff.mp e with ⟨r,rfl,hr⟩|⟨r,hr,he⟩
  · rw [List.sum_append,← add_assoc]
    exact g r v hr hv
  by_cases hr' : r=[]
  · subst r
    rw [List.append_nil] at hr
    subst p
    rw [List.nil_append] at he
    simpa using g [] q rfl (he ▸ hv)
  exact h u r hr hr'

theorem BeforeFace.tail (h : BeforeFace V T β x (p++q)) :
    BeforeFace V T β (x+p.sum) q := by
  intro u v he hv
  simpa only [List.sum_append,add_assoc] using
    h (p++u) v (by rw [he,List.append_assoc]) hv

theorem Exposed.plain (h : Exposed V T β x cs) (hn : NoFace V T β x cs) :
    BeforeFace V T β x (moves cs) := by
  induction cs generalizing x with
  | nil => exact .nil
  | cons D cs ih =>
    have hh := (h [] D cs rfl).resolve_left (not_exists.mpr (hn [] D cs rfl))
    have ht : Exposed V T β (x+D.moves.sum) cs := by
      simpa using (Exposed.split (cs := [D]) (ds := cs) h).2
    have he : NoFace V T β (x+D.moves.sum) cs := by
      intro us B vs hf
      simpa only [moves_cons,List.sum_append,add_assoc] using hn (D::us) B vs (by rw [hf];rfl)
    rw [moves_cons]
    exact BeforeFace.append (by simpa using hh) (ih ht he)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
