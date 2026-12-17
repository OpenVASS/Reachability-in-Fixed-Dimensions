import Statements.LetterBands
import Proofs.Upper.StockService.Split
import Proofs.Upper.OmitTests.Cut

/-! The mass difference between two cuts is bounded by travel, without
an extra factor of two. Each cut of the list can be realized by a cut
of the underlying visit, with access to the same letter on both parts. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}

open Outer

variable {n F j : ℕ} {U : ℝ}


namespace LetterBands

theorem mass_between (h : R ⊆ T) (hu : u <+: p) (hv : v <+: p) :
    mass R (x+u.sum) ≤ mass R (x+v.sum) + travel T p := by
  refine le_trans ?_ (add_le_add le_rfl
    (mass_mono h (x := expense p) (fun _ _ => expense_nonneg _ _)))
  rw [← mass_add]
  apply mass_le
  intro i _
  simp only [Pi.add_apply]
  linarith only [Ledger.credit hu i, Ledger.debit hv i]

theorem dichotomy (h : R ⊆ T) (ht : travel T p ≤ B) :
    Ledger.Floor R x p B ∨ ∀ u, u <+: p → mass R (x+u.sum) ≤ 2*B := by
  by_cases hf : Ledger.Floor R x p B
  · exact .inl hf
  unfold Ledger.Floor at hf
  push Not at hf
  obtain ⟨v,hv,hv'⟩ := hf
  refine .inr ?_
  intro u hu
  linarith only [mass_between (x := x) h hu hv,ht,hv']

theorem split (hc : (Visit.mk a b I (u++v)).Valid G A)
    (hp : PoolAt G A (Visit.mk a b I (u++v))) :
    ∃ j, (Visit.mk a j I u).Valid G A ∧ PoolAt G A (Visit.mk a j I u) ∧
      (Visit.mk j b I v).Valid G A ∧ PoolAt G A (Visit.mk j b I v) := by
  obtain ⟨j,hj,hb,hu,hv⟩ := offered_split (u := u) (v := v) hc.source
  refine ⟨j,⟨hj,hb.trans hc.end_le,hu,?_,hp j hj hb⟩,?_,
    ⟨hb,hc.end_le,hv,?_,hp b hc.order le_rfl⟩,?_⟩
  · exact fun i h h' => hc.include_moves i h (h'.trans hb)
  · exact fun i h h' => hp i h (h'.trans hb)
  · exact fun i h h' => hc.include_moves i (hj.trans h) h'
  exact fun i h h' => hp i (hj.trans h) h'

end LetterBands

end VASS.Ordinary.Raw.Terminal.Retain
