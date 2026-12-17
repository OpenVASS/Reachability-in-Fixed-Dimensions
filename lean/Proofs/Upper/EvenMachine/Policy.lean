import Statements.EvenPolicy
import Proofs.Upper.EvenMachine.Read

namespace VASS.Ordinary.EvenMachine

open Numerical
open scoped Classical

variable {X : Type} {V : (X → ℕ) → Prop} {N : X → ℕ} {w : X → Word}
    {p : ℕ → Prop} {d : ℕ}

theorem selects_all : Selects eligible := by
  refine ⟨fun _ h => h,?_⟩
  intro X V d hd
  replace hd : Computes 3 V d := hd
  exact (Test.le (.const 6) hd).and (Test.eq (remainder hd (.const 2)) (.const 0))

theorem selects_one (hd : eligible d) : Selects (· = d) := by
  refine ⟨fun i e => e.symm ▸ hd,?_⟩
  intro X V n hn
  exact Test.eq hn (.const d)

theorem selected_one (d : ℕ) (w : Word) : selected (· = d) w ↔ language d w := by
  simp [selected]

theorem computes_index (hp : Selects p) (hl : Computes 3 V (fun x => (w x).length))
    (hw : Computes 3 V (fun x => encode (w x))) :
    Computes 3 V (fun x => clockIndex p (w x)) := by
  have hu := hp.2 (index V) _ Computes.idx
  have hv := (binary_tests (index V) _ _ (fun z => w z.1) Computes.idx (Computes.const 0) hl.fst hw.fst).1
  have h := (hu.and hv).ite ((quotient .idx (.const 2)).sub (.const 3)) (.const 0)
  exact (Computes.const 3).add ((hl.add (.const 1)).total h)

theorem test_accepts (hp : Selects p) (hn : Computes 3 V N)
    (hl : Computes 3 V (fun x => (w x).length))
    (hw : Computes 3 V (fun x => encode (w x))) :
    Test V (fun x => accepts p (w x) (N x)) := by
  have hu := hp.2 (index V) _ Computes.idx
  have hv := (binary_tests (index V) _ _ (fun z => w z.1) Computes.idx hn.fst hl.fst hw.fst).2
  exact Test.some_lt (hl.add (.const 1)) (hu.and hv)

theorem computes_reply (hp : Selects p) (hn : Computes 3 V N)
    (hl : Computes 3 V (fun x => (w x).length))
    (hw : Computes 3 V (fun x => encode (w x))) :
    Computes 3 V (fun x => encode [reply p (w x) (N x)]) := by
  have he : (fun x => encode [reply p (w x) (N x)]) =
      fun x => if accepts p (w x) (N x) then 3 else 2 := by
    funext x
    unfold reply
    split <;> rfl
  rw [he]
  exact (test_accepts hp hn hl hw).ite (.const 3) (.const 2)

theorem policy_tests : PolicyTests := by
  intro p hp X V N w hn hl hw
  exact ⟨computes_index hp hl hw,computes_reply hp hn hl hw⟩

end VASS.Ordinary.EvenMachine
