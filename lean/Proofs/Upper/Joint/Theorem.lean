import Proofs.Upper.Joint.Close
import Proofs.Upper.Joint.Encode
import Proofs.Upper.Abundance.Growth

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

open Bounds

theorem uniform : ∃ c, ∀ B, limit B + 1 ≤ elementary c B ∧
    B*scale B*scale B*B ≤ elementary c B := by
  have hb := elementary_start (id : ℕ → ℕ)
  have hw : Within (elementaryFamily id) width :=
    ((((Within.const 5).mul hb).mul hb).add hb)
  have hl : Within (elementaryFamily id) limit := hw.box_bound hw hb
  have hs : Within (elementaryFamily id) scale :=
    ((Within.const 1).add hl).add (hb.mul (hw.mul hl))
  exact (hl.add (.const 1)).pair (((hb.mul hs).mul hs).mul hb)

theorem joint : Joint := by
  obtain ⟨c,hc⟩ := uniform
  refine ⟨c,?_⟩
  intro d B s hb hd hs hx hy h
  obtain ⟨M,hm⟩ := encode hb hd h
  exact Exec.weaken (Model.close hm hb hd hs hx hy (hc B).1)
    ((Nat.mul_le_mul_left _ hs).trans (hc B).2)

end VASS.Ordinary.Raw.Chain
