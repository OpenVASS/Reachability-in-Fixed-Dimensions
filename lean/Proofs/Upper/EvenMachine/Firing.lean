import Statements.EvenFiring
import Proofs.Upper.EvenMachine.Certificates

/-! Use one bounded test for each coordinate. Moving the
negative field to the opposite side avoids any arithmetic
subtraction on the actual counter values. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X Y : Type} {V : (X → ℕ) → Prop} {U : (Y → ℕ) → Prop}
    {f g n b : X → ℕ} {P Q : X → Prop} {R : X × ℕ → Prop}
    {w : X → Word}
variable {d m z y N l c B t j u : X → ℕ}

theorem test_rows (hd : Computes 3 V d)
    (hb : Computes 3 V b) (hz : Computes 3 V z) (ht : Computes 3 V t)
    (hB : Computes 3 V B) (hy : Computes 3 V y) (hu : Computes 3 V u) :
    Test V (fun x => row (d x) (b x) (z x) (t x) = row (d x) (B x) (y x) (u x)) := by
  have h₁ := table_calc hb (hd.add (.const 1)) hz ht (.const 0)
  have h₂ := table_calc hB (hd.add (.const 1)) hy hu (.const 0)
  have h₀ := Test.eq h₁ h₂
  have h₃ := table_calc hb.fst (hd.fst.add (.const 1)) hz.fst ht.fst (Computes.idx.add (.const 1))
  have h₄ := table_calc hB.fst (hd.fst.add (.const 1)) hy.fst hu.fst (Computes.idx.add (.const 1))
  refine (h₀.and (Test.all_lt hd (Test.eq h₃ h₄))).iff ?_
  intro x
  constructor
  · rintro ⟨hp,hs⟩
    exact Config.eq hp fun i => hs i i.isLt
  · intro he
    exact ⟨congrArg Config.pc he,fun i hi => congrFun (congrArg Config.stock he) ⟨i,hi⟩⟩

theorem test_fires (hd : Computes 3 V d) (hb : Computes 3 V b)
    (hz : Computes 3 V z) (hy : Computes 3 V y) (hj : Computes 3 V j)
    (hB : Computes 3 V B) (hc : Computes 3 V c) (ht : Computes 3 V t) :
    Test V (fun x => (arcAt (d x) (b x) (z x) (y x) (j x)).Fires
      (row (d x) (B x) (c x) (t x)) (row (d x) (B x) (c x) (t x+1))) := by
  have h₁ := table_calc hb (hd.add (.const 1)) hz (hj.add (.const 1)) (.const 0)
  have h₂ := table_calc hb (hd.add (.const 1)) hy (hj.add (.const 1)) (.const 0)
  have h₃ := table_calc hB (hd.add (.const 1)) hc ht (.const 0)
  have h₄ := table_calc hB (hd.add (.const 1)) hc (ht.add (.const 1)) (.const 0)
  have entry {b z j : X → ℕ} (h : Computes 3 V b) (a : Computes 3 V z) (r : Computes 3 V j) :=
    table_calc h.fst (hd.fst.add (.const 1)) a.fst r.fst (Computes.idx.add (.const 1))
  have hplus := entry hb hz (hj.add (.const 1))
  have hminus := entry hb hy (hj.add (.const 1))
  have hleft := entry hB hc ht
  have hright := entry hB hc (ht.add (.const 1))
  have stocks := Test.all_lt hd (Test.eq (hright.add hminus) (hleft.add hplus))
  refine ((Test.eq h₃ h₁).and ((Test.eq h₄ h₂).and stocks)).iff ?_
  intro x
  simp only [Arc.Fires,arcAt,row,Function.comp_apply]
  constructor
  · rintro ⟨hp,hq,hs⟩
    refine ⟨hp,hq,fun i => ?_⟩
    have := hs i i.isLt
    omega
  · rintro ⟨hp,hq,hs⟩
    refine ⟨hp,hq,fun i hi => ?_⟩
    have := hs ⟨i,hi⟩
    dsimp only at this
    omega

end VASS.Ordinary.EvenMachine
