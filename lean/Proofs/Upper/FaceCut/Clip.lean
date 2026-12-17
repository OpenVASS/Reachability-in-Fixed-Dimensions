import Proofs.Upper.FaceCut.Strict
import Proofs.Upper.FaceCut.Mark

/-! The pool hypothesis is needed only at the new boundary of a
split visit. Empty lists and marks at the entrance cost one visit. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem expose_one (hD : D.Valid G C) (hp : PoolAt G C D)
    (V : Space d) (T : Finset (Fin d)) (β : ℝ) (x : Stock d) :
    ∃ ds : List (Visit d P), Visits G C D.first (D.last+1) ds ∧ PoolsAt G C ds ∧
      Coarsens D.moves (moves ds) ∧ ds.length ≤ 2 ∧ Exposed V T β x ds := by
  obtain ⟨p,hc,ha⟩ := make_apart hD.source hD.order
  have hs (hx : (∃ S, LowFace V T S x β) ∨ BeforeFace V T β x p) :
      ∃ ds : List (Visit d P), Visits G C D.first (D.last+1) ds ∧ PoolsAt G C ds ∧
        Coarsens D.moves (moves ds) ∧ ds.length ≤ 2 ∧ Exposed V T β x ds := by
    have hv := valid_replace hD ha.offers
    refine ⟨[Retain.replace D p],.cons hv (.nil _),
      PoolsAt.cons (D := Retain.replace D p) hp PoolsAt.nil,?_,Nat.le_succ 1,?_⟩
    · simpa [Retain.replace] using hc
    exact Exposed.cons .nil hx
  rcases first_mark V T β x p with h|⟨u,v,he,hv,hu,hm⟩
  · exact hs (.inr h)
  by_cases he' : u=[]
  · subst u
    exact hs (.inl (by simpa using hm))
  obtain ⟨j,hj,hb,h₁,h₂⟩ := ha.cut he he' hv
  obtain ⟨hL,pL⟩ := hp.crop hD le_rfl hj hb.le h₁
  obtain ⟨hR,pR⟩ := hp.crop hD (hj.trans (Nat.le_succ _)) hb le_rfl h₂
  refine ⟨[⟨D.first,j,D.letter,u⟩,⟨j+1,D.last,D.letter,v⟩],
    .cons hL (.cons hR (.nil _)),PoolsAt.cons pL (PoolsAt.cons pR PoolsAt.nil),?_,le_rfl,?_⟩
  · rw [he] at hc
    simpa using hc
  exact Exposed.cons (Exposed.cons .nil (.inl hm)) (.inr hu)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
