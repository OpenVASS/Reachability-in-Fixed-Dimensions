import Proofs.Upper.EvenMachine.Writer

/-! Compare the entire encoded word before testing the graph.
The list lengths, entries, path length and all cut entries are
quantified over explicitly bounded ranges. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X Y : Type} {V : (X → ℕ) → Prop} {U : (Y → ℕ) → Prop}
    {f g n b : X → ℕ} {P Q : X → Prop} {R : X × ℕ → Prop}
    {w : X → Word}
variable {d m z y N l c B t j u : X → ℕ}

theorem binary_tests : BinaryTests := by
  intro X V d N w hd hN hl hw
  replace hd : Computes 3 V d := hd
  replace hN : Computes 3 V N := hN
  replace hl : Computes 3 V (fun x => (w x).length) := hl
  replace hw : Computes 3 V (fun x => encode (w x)) := hw
  have hb := (Computes.const 2).pow hl
  have hm := hl.add (.const 1)
  have hz := table_limit hd.fst .idx hb.fst
  have hy := hz.fst
  have hd' := hd.fst.fst.fst
  have hb' := hb.fst.fst.fst
  have hm' : Computes 3 (index (index (index V))) (fun v => v.1.1.2) := Computes.idx.fst.fst
  have hz' : Computes 3 (index (index (index V))) (fun v => v.1.2) := Computes.idx.fst
  have h := candidate_written hd' hm' hb' hz' .idx
  have hmatch := (Test.eq h.encode hw.fst.fst.fst).iff (fun _ => encode_inj.eq_iff)
  have hs := test_short hd' hm' hb' hz' .idx hN.fst.fst.fst (fun _ => Nat.two_pow_pos _)
  constructor
  · exact (Test.some_lt hm (Test.some_lt hz (Test.some_lt hy hmatch))).iff
      (fun x => (valid_test (d x) (w x)).symm)
  · exact (Test.some_lt hm (Test.some_lt hz (Test.some_lt hy (hmatch.and hs)))).iff
      (fun x => (bounded_test (d x) (N x) (w x)).symm)

end VASS.Ordinary.EvenMachine
