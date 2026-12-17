import Proofs.Upper.Gap.Choose
import Proofs.Upper.Gap.Close
import Proofs.Upper.Gap.Test

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

open Bounds

def threshold (D : ℕ) := portLimit (maximum D)+1

def result (c D : ℕ) := lengthBudget c (maximum D) (maximum D)*D

theorem port_mono (h : i ≤ j) : portLimit i ≤ portLimit j :=
  exp_mono (by omega)

theorem budget_mono {c : ℕ} (hp : P ≤ U) (hr : R ≤ W) :
    lengthBudget c P R ≤ lengthBudget c U W :=
  Nat.add_le_add (elementary_mono _ hr)
    (Nat.mul_le_mul (Nat.mul_le_mul hp (exp_mono hr)) (exp_mono hr))

theorem Prepared.execute {c : ℕ} (h : Prepared s c D (threshold D)) (hp : 0 < D)
    (hd : d ≤ D) (hs : s.size ≤ D) (hx : Bounded D s.first) (hy : Bounded D s.last) :
    s.Closed (result c D) := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨B,R,hb,hb',hr,ha,he,hu⟩ := choose (hg.trans (Nat.mul_le_mul_left _ hs))
  obtain ⟨H,hH⟩ := h B R hb hb' hr ha
  have hw := power hp hb'
  have ht : portLimit R < threshold D := Nat.lt_succ_of_le (port_mono hu)
  have hz := close hH (hd.trans hw) (hs.trans hw) (hx.mono hw) (hy.mono hw) he ht
  exact hz.weaken (Nat.mul_le_mul (budget_mono (hr.trans hu) hu) hs)

theorem uniform (a c : ℕ) :
    ∃ b, ∀ L,
      let D := elementary a L
      result c D ≤ elementary b L ∧ L+2*((threshold D+1)*D) ≤ elementary b L := by
  let s := id (α := ℕ)
  have h := elementary_start s
  have hd := h.elementary a
  have hp := ((Within.const 4).mul hd).add (.const 12)
  have hr : Within (elementaryFamily s) (fun L => maximum (elementary a L)) :=
    (hd.add (.const 2)).pow (hp.pow ((hd.mul hd).add (.const 1)))
  have ht := (Within.const 2).pow hr
  have hm := ((hr.elementary c).add ((hr.mul ht).mul ht)).mul hd
  have hb : Within (elementaryFamily s) (fun L => threshold (elementary a L)) :=
    ((Within.const 2).pow (hr.add (hr.lower fun _ => Nat.div_le_self _ 2))).add (.const 1)
  exact hm.pair (h.add ((Within.const 2).mul ((hb.add (.const 1)).mul hd)))

end Gap
end VASS.Ordinary.Raw.Chain
