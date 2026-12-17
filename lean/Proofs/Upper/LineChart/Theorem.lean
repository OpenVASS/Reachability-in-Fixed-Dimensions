import Proofs.Upper.LineChart.Build
import Proofs.Upper.LineChart.Error

namespace VASS.Ordinary.Raw.Chart

open Linear Linear.Grouping Linear.Ordered
variable {d L M N B D E R p q : ℕ}
    {G H w u v : List (Arc d)} {i j k l : Fin d} {J : Journey d}
    {π : Raw.Price d} {x y z f : Row d} {A : Axis d} {C : Chart d}
    {a b s t : ℤ}

theorem cost_le {x y : Config d} (hw : Run G x w y)
    (hp : π.Proper G) (hf : π.Small L) :
    (cost π.row w).natAbs ≤ π.total x y + (L+L) := by
  have he := hp.total_eq hw
  rw [Price.level,Price.level,hw.cost_eq] at he
  have := hf.2 x.pc
  have := hf.2 y.pc
  omega

def multiplier (L : ℕ) := bound L+L*(L+L)+L

theorem combine {x y z r : ℤ}
    (he : (a*x - (b*y + s*z + t*r)).natAbs ≤ bound L) (hp : 0 < a)
    (hb : b.natAbs ≤ L) (hs : s.natAbs ≤ L) (ht : t.natAbs ≤ L)
    (hr : r.natAbs ≤ R+(L+L)) :
    x.natAbs ≤ multiplier L * (1+z.natAbs+y.natAbs+R) := by
  have h₁ : x.natAbs ≤ (a*x).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : (b*y + s*z + t*r).natAbs ≤ L*y.natAbs + L*z.natAbs + L*(R+(L+L)) := by
    refine (Int.natAbs_add_le ..).trans
      (Nat.add_le_add ((Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ ?_)) ?_)
    · rw [Int.natAbs_mul];exact Nat.mul_le_mul_right _ hb
    · rw [Int.natAbs_mul];exact Nat.mul_le_mul_right _ hs
    · rw [Int.natAbs_mul];exact Nat.mul_le_mul ht hr
  have h₃ := (Int.natAbs_add_le ..).trans (Nat.add_le_add he h₂)
  rw [sub_add_cancel,mul_add L R] at h₃
  have hl : L ≤ multiplier L := Nat.le_add_left ..
  have := Nat.mul_le_mul_right R hl
  have := Nat.mul_le_mul_right y.natAbs hl
  have := Nat.mul_le_mul_right z.natAbs hl
  have hm : bound L + L*(L+L) ≤ multiplier L := Nat.le_add_right ..
  rw [mul_add,mul_add,mul_add,mul_one]
  omega

end VASS.Ordinary.Raw.Chart

namespace VASS.Ordinary.Raw

open Bounds

theorem chart_error : ChartError := by
  obtain ⟨c,hc⟩ := Chart.allowance
  refine ⟨c,?_⟩
  intro d G π i j l a b s t L hd hl hv hf ha hb hs ht he p q u hw
  exact (Chart.estimate hd hl hv hf.1 ha hb hs ht he hw).trans (hc L)

theorem chart_estimate : ChartEstimate := by
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := (Chart.allowance.add (h.mul (h.add h))).add h
  refine ⟨c,?_⟩
  intro d J π i j l a b s t L hd hl hv hw hp hf ha ha' hb hs ht he
  have hx := Chart.estimate hd hl hv hf.1 ha' hb hs ht he hw.walk
  exact (Chart.combine hx ha hb hs ht (Chart.cost_le hw hp hf)).trans
    (Nat.mul_le_mul_right _ (hc L))

end VASS.Ordinary.Raw
