import Proofs.Upper.EvenMachine.Policy
import Proofs.Transducer.Code

/-! The ceiling clock and reply use the existing binary tests with a
computable dimension selector. -/

namespace VASS.Ordinary.HalfMachine

open Numerical Printer EvenMachine
open scoped Classical

def Select (p : ℕ → Prop) : Prop :=
  ∀ {X : Type} (V : (X → ℕ) → Prop) (d : X → ℕ),
    (∃ t, Eval 3 V d t) → Test V (fun x => p (d x))

theorem select_all : Select (fun _ => True) := by
  intro X V d hd
  exact Test.true_

theorem select_one (d : ℕ) : Select (· = d) := by
  intro X V n hn
  exact Test.eq hn (.const d)

noncomputable def clock (p : ℕ → Prop) (w : Word) :=
  3 + Numerical.sum (fun i => if p i ∧ valid i w then (i + 1) / 2 - 3 else 0) (w.length + 1)

theorem index_eval {p : ℕ → Prop} (hp : Select p) : Computes 3 wordVars (clock p) := by
  have hl : Computes 3 wordVars List.length := .var (.inr rfl)
  have hw : Computes 3 wordVars encode := .var (.inl rfl)
  have hu := hp (index wordVars) Prod.snd Computes.idx
  have hv := (binary_tests (index wordVars) _ _ Prod.fst Computes.idx
    (Computes.const 0) hl.fst hw.fst).1
  have hg : Computes 3 (index wordVars) (fun z : Word × ℕ => (z.2 + 1) / 2 - 3) :=
    (quotient (Computes.idx.add (.const 1)) (.const 2)).sub (.const 3)
  exact (Computes.const 3).add ((hl.add (.const 1)).total ((hu.and hv).ite hg (.const 0)))

theorem reply_eval {p : ℕ → Prop} (hp : Select p) (N : Word → ℕ) :
    Computes 3 (fun g => g = N ∨ wordVars g) (fun w => encode [EvenMachine.reply p w (N w)]) := by
  let V (g : Word → ℕ) := g = N ∨ wordVars g
  have hn : Computes 3 V N := .var (.inl rfl)
  have hl : Computes 3 V List.length := .var (.inr (.inr rfl))
  have hw : Computes 3 V encode := .var (.inr (.inl rfl))
  have hu := hp (index V) Prod.snd Computes.idx
  have hv := (binary_tests (index V) _ _ Prod.fst Computes.idx hn.fst hl.fst hw.fst).2
  have ha : Test V (fun w => accepts p w (N w)) :=
    Test.some_lt (hl.add (.const 1)) (hu.and hv)
  have he : (fun w => encode [EvenMachine.reply p w (N w)]) =
      fun w => if accepts p w (N w) then 3 else 2 := by
    funext w
    unfold EvenMachine.reply
    split <;> rfl
  rw [he]
  exact ha.ite (.const 3) (.const 2)

end VASS.Ordinary.HalfMachine
