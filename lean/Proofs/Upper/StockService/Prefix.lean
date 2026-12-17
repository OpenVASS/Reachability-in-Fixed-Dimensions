import Proofs.Upper.StockService.Basic
import Proofs.Upper.TimedSites.Order

/-! The indexed and list forms of the stock obligations agree at every cut. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

theorem test_iff {n : ℕ} (f : Fin n → Stock d) :
    Ledger.Paid T x (List.ofFn f) ↔ Keeps T x f := by
  induction n generalizing x with
  | zero =>
    simp only [List.ofFn_zero]
    constructor
    · intro hp i hi k
      rw [before_full _ (Nat.zero_le _)]
      simpa using hp.start hi
    · intro hp u hu i hi
      obtain rfl := List.eq_nil_of_prefix_nil hu
      simpa using hp i hi 0
  | succ n ih =>
    let g : Fin n → Stock d := fun i => f i.succ
    rw [List.ofFn_succ]
    change Ledger.Paid T x ([f 0] ++ List.ofFn g) ↔ _
    constructor
    · intro hp i hi k
      cases k with
      | zero => simpa using hp.start hi
      | succ k =>
        have h : Ledger.Paid T (x+f 0) (List.ofFn g) := by simpa using hp.last
        have h' := (ih g).mp h i hi k
        rw [Timed.advance,Pi.add_apply,← add_assoc]
        exact h'
    · intro hp
      have hx : ∀ i ∈ T, 0 ≤ x i := fun i hi => by simpa using hp i hi 0
      have hg : Keeps T (x+f 0) g := by
        intro i hi k
        have h := hp i hi (k+1)
        rw [Timed.advance,Pi.add_apply,← add_assoc] at h
        exact h
      have hp' := (ih g).mpr hg
      exact (Ledger.Paid.single hx (fun _ hi => hp'.start hi)).append (by simpa using hp')

end VASS.Ordinary.Raw.Terminal.Outer
