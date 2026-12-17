import Statements.BandJobs

/-! WA E.5. Assign the common edits to their original return and
position and use the same cumulative debit as in Lemma E. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Linear.Edit
open scoped Classical

variable {d : ℕ} {I K U : Type}

noncomputable def Job.atPlace (a : K) (t : ℕ) : Job d K I → Option (Action d)
  | .apply a' s z => if a = a' ∧ t = s then some z else none
  | .omit _ _ => none

noncomputable def actions (v : List (Job d K I)) (a : K) (t : ℕ) :=
  v.filterMap (Job.atPlace a t)

noncomputable def debits (D : K → Shorten.Slot d I) (Y : K → ℕ → Place d)
    (v : List (Job d K I)) (a : K) (t : ℕ) (i : Fin d) :=
  debit (Job.move D Y) v t (a,i)

def JobDebits : Prop :=
  ∀ {d : ℕ} {I K U : Type} [Fintype I] [Fintype K] (E : Band) (k h : ℕ)
    (D : K → Shorten.Slot d I) (A : I → U → ℤ) (W : Shorten.Inventory d K U)
    (V : K → ℕ) (Y : K → ℕ → Place d) (b : List (I → ℤ)) (v : List (Job d K I)),
    Table E k h D A W V Y b → Jobs E h D Y b v →
    ∀ a, Certified E (D a) h (Y a) (actions v a) (debits D Y v a) ∧
      ∃ w, (D a).valid w (V a + 2*E.budget) ∧ (w ++ removals (actions v a) h).Perm (W.word a)

end VASS.Ordinary.Travel.Pricing.Tiles
