import Proofs.Upper.ActualLedger.Integral
import Proofs.Upper.AdvanceRays.Theorem
import Proofs.Upper.FreeSelection.Theorem

/-! Use the actual alphabet on a comparison. The stock plans at visit boundaries
split into bounded plans with exact coordinate variation. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

theorem letter_columns (d P : ℕ) :
    Ledger.SmallColumns (@Letter.generates d P) (columnBound d P) := by
  rintro C _ ⟨a,_,rfl⟩
  refine ⟨Letter.row (L := P) a,?_,rfl⟩
  intro i
  have h := (a i).isLt
  unfold Letter.row
  omega

theorem ActualLedger.pool (ha : ActualLedger G H C E m)
    (hr : Run G C.start C.word C.finish) (hb : Alphabet G P) (T : Finset (Fin d)) :
    ∃ cs : List (Visit d P), Visits G C 0 (C.word.length+1) cs ∧
      cs.length ≤ G.length+1 ∧ cs.flatMap Visit.moves = m ∧
      let u := cs.map fun D => D.moves.sum
      Ledger.Assigned Visit.letter Letter.generates cs u ∧
      Ledger.Preserves m u ∧ Ledger.Paid T (opening C E) u ∧ Ledger.Separated T u ∧
      Ledger.Blend Visit.letter Letter.generates T
        (Ledger.rayCost d cs.length (columnBound d P)) cs (opening C E) u := by
  obtain ⟨cs,hcs,hn,rfl⟩ := visit_word _ _ P hr hb.1
    (fun Z hz => (hb.2 G (List.Subset.refl _) Z hz).1) m ha.source
  obtain ⟨hco,ht⟩ := hcs.coarsens
  obtain ⟨hp,hs⟩ := ha.grouped hco T
  refine ⟨cs,hcs,hn,rfl,ht,hco.preserves,hp,hs,?_⟩
  refine Ledger.advance_rays _ _ _ _ _ _ _ (letter_columns d P) ht ?_ hp
  intro i
  unfold opening
  positivity

end VASS.Ordinary.Raw.Terminal.Outer
