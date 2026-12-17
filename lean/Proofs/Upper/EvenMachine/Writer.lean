import Proofs.Upper.EvenMachine.Fields
import Proofs.Upper.EvenHard.Magnitude

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X Y : Type} {V : (X → ℕ) → Prop} {U : (Y → ℕ) → Prop}
    {f g n b : X → ℕ} {P Q : X → Prop} {R : X × ℕ → Prop}
    {w : X → Word}
variable {d m z y N l c B t j u : X → ℕ}

theorem signed_written (hf : Computes 3 V f) (hg : Computes 3 V g) :
    Written 3 V (fun x => signed ((f x:ℤ)-g x)) := by
  simp only [signed_diff]
  exact (sign_written hf hg).append (written_magnitude ((hf.sub hg).add (hg.sub hf)))

theorem row_written (hd : Computes 3 V d) (hb : Computes 3 V b) (hz : Computes 3 V z) :
    Written 3 V (fun x => configuration (row (d x) (b x) (z x) 0)) := by
  have hh := written_magnitude (table_calc hb (hd.add (.const 1)) hz (.const 0) (.const 0))
  have hs := written_magnitude (table_calc hb.fst (hd.fst.add (.const 1)) hz.fst (.const 0)
    (Computes.idx.add (.const 1)))
  have he (x : X) :
      vector magnitude (d x) (row (d x) (b x) (z x) 0).stock =
        concat (fun i => magnitude (table (b x) (d x+1) (z x) 0 (i+1))) (d x) :=
    vector_concat magnitude (d x) (fun i => table (b x) (d x+1) (z x) 0 (i+1))
  simp only [configuration,he]
  exact hh.append (Written.over hd hs)

theorem arc_written (hd : Computes 3 V d) (hb : Computes 3 V b)
    (hz : Computes 3 V z) (hy : Computes 3 V y) (ht : Computes 3 V t) :
    Written 3 V (fun x => edge (arcAt (d x) (b x) (z x) (y x) (t x))) := by
  have h₁ := written_magnitude (table_calc hb (hd.add (.const 1)) hz (ht.add (.const 1)) (.const 0))
  have h₂ := written_magnitude (table_calc hb (hd.add (.const 1)) hy (ht.add (.const 1)) (.const 0))
  let entry (z : X → ℕ) (x : X) (i : ℕ) :=
    table (b x) (d x+1) (z x) (t x+1) (i+1)
  have cell {z} (h : Computes 3 V z) :
      Computes 3 (index V) (fun v => entry z v.1 v.2) :=
    table_calc hb.fst (hd.fst.add (.const 1)) h.fst (ht.fst.add (.const 1))
      (Computes.idx.add (.const 1))
  have he (x : X) :
      vector signed (d x) (arcAt (d x) (b x) (z x) (y x) (t x)).change =
        concat (fun i => signed ((entry z x i:ℤ) - entry y x i)) (d x) :=
    vector_concat signed (d x) (fun i => (entry z x i:ℤ) - entry y x i)
  simp only [edge,he]
  exact (h₁.append h₂).append (Written.over hd (signed_written (cell hz) (cell hy)))

theorem candidate_written (hd : Computes 3 V d) (hm : Computes 3 V m) (hb : Computes 3 V b)
    (hz : Computes 3 V z) (hy : Computes 3 V y) :
    Written 3 V (fun x => pack (candidate (d x) (m x) (b x) (z x) (y x))) := by
  have he (x : X) :
      sequence edge (candidate (d x) (m x) (b x) (z x) (y x)).graph =
        concat (fun t => edge (arcAt (d x) (b x) (z x) (y x) t)) (m x) :=
    sequence_concat edge (m x) (arcAt (d x) (b x) (z x) (y x))
  have hlen (x : X) :
      (candidate (d x) (m x) (b x) (z x) (y x)).graph.length = m x := List.length_ofFn
  simp only [pack,he,hlen]
  exact ((((written_count hd).append (written_count hm)).append
    (row_written hd hb hz)).append (row_written hd hb hy)).append
      (Written.over hm (arc_written hd.fst hb.fst hz.fst hy.fst .idx))

end VASS.Ordinary.EvenMachine
