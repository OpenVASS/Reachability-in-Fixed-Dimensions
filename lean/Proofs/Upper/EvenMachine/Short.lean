import Proofs.Upper.EvenMachine.Firing

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X Y : Type} {V : (X → ℕ) → Prop} {U : (Y → ℕ) → Prop}
    {f g n b : X → ℕ} {P Q : X → Prop} {R : X × ℕ → Prop}
    {w : X → Word}
variable {d m z y N l c B t j u : X → ℕ}

theorem test_step (hd : Computes 3 V d) (hm : Computes 3 V m) (hb : Computes 3 V b)
    (hz : Computes 3 V z) (hy : Computes 3 V y)
    (hB : Computes 3 V B) (hc : Computes 3 V c) (ht : Computes 3 V t) :
    Test V (fun x => ∃ a ∈ (candidate (d x) (m x) (b x) (z x) (y x)).graph,
      a.Fires (row (d x) (B x) (c x) (t x)) (row (d x) (B x) (c x) (t x+1))) := by
  have h := Test.some_lt hm (test_fires hd.fst hb.fst hz.fst hy.fst .idx hB.fst hc.fst ht.fst)
  refine h.iff ?_
  intro x
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩,he⟩
  · rintro ⟨a,ha,hf⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨i,i.isLt,hf⟩

theorem test_certificate (hd : Computes 3 V d) (hm : Computes 3 V m)
    (hb : Computes 3 V b) (hz : Computes 3 V z) (hy : Computes 3 V y)
    (hB : Computes 3 V B) (hc : Computes 3 V c) (hl : Computes 3 V l) :
    Test V (fun x => certifies (candidate (d x) (m x) (b x) (z x) (y x))
      (row (d x) (B x) (c x)) (l x)) :=
  (test_rows hd hB hc (.const 0) hb hz (.const 0)).and
    ((test_rows hd hB hc hl hb hy (.const 0)).and (Test.all_lt hl
      (test_step hd.fst hm.fst hb.fst hz.fst hy.fst hB.fst hc.fst .idx)))

theorem table_limit (hd : Computes 3 V d) (hl : Computes 3 V l) (hB : Computes 3 V B) :
    Computes 3 V (fun x => tableLimit (d x) (l x) (B x)) :=
  (hB.pow (hd.add (.const 1))).pow (hl.add (.const 1))

theorem test_short (hd : Computes 3 V d) (hm : Computes 3 V m)
    (hb : Computes 3 V b) (hz : Computes 3 V z) (hy : Computes 3 V y)
    (hN : Computes 3 V N) (hpos : ∀ x, 0 < b x) :
    Test V (fun x => Short (candidate (d x) (m x) (b x) (z x) (y x)) (N x)) := by
  have hB := (hN.add (.const 1)).mul hb
  have hlimit := table_limit hd.fst .idx hB.fst
  have h := test_certificate hd.fst.fst hm.fst.fst hb.fst.fst hz.fst.fst hy.fst.fst
    hB.fst.fst .idx Computes.idx.fst
  exact (Test.some_lt (hN.add (.const 1)) (Test.some_lt hlimit h)).iff fun x =>
    (table_paths (d x) (m x) (b x) (z x) (y x) (N x) (hpos x)).symm

theorem firing_test : FiringTest := fun _ _ _ _ _ _ _ => test_short

end VASS.Ordinary.EvenMachine
