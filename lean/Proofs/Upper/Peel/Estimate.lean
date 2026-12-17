import Statements.Peel
import Proofs.Upper.SelectAxis.Theorem
import Proofs.Upper.Literal.Free

namespace VASS.Ordinary.Raw.Reward

open Chain Rounding
variable {d m L M N B D E F K T X H p q r : ℕ} {J : Journey d}
    {G W w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Chart d} {σ : ℤ} {z : Row d}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y : Config d}

theorem Loop.along (hw : Loop (unpaid π G) i k σ p w)
    (hA : A.Valid G π i k L) (l : Fin d) :
    A.direction k * effect w l = A.direction l * effect w k := by
  have h := hA.equation _ (closed_space (hw.1.mono (Price.free_subset π G))) l
  have he : pairing π.row (effect w) = 0 := (Price.free_cost hw.1).trans (sub_self _)
  rw [hw.2.1,he,mul_zero,mul_zero,add_zero,add_zero] at h
  exact h

theorem Loop.tiny (hw : Loop (unpaid π G) i k σ p w)
    (hv : BoundUpdates G L) (hl : w.length ≤ L) (l : Fin d) :
    (effect w l).natAbs ≤ L*L :=
  (effect_bound (hw.1.mono (Price.free_subset π G)).subset l L
    (fun _ e => hv _ e l)).trans (Nat.mul_le_mul_right _ hl)

namespace Peel

def drift (L : ℕ) := (2+L*L)*Chart.multiplier L

theorem residual (hd : d ≤ L) (hj : Served L J) (hS : Sector J π i j k σ F L)
    (hw : Loop (unpaid π J.graph) i k σ p w)
    (hn : (effect J.word k - (N : ℤ)*effect w k).natAbs ≤ L*L) (l : Fin d) :
    ((J.finish.stock l : ℤ)-J.start.stock l-(N : ℤ)*effect w l).natAbs ≤
      width J π i * drift L := by
  obtain ⟨A,hA,_⟩ := hS.chart
  have ha := hw.along hA l
  have h := Chart.estimate hd hj.length hj.updates hS.small.1 (hA.small k) (hA.small l)
    (hA.stride l) (hA.fee l) (i := i) (j := k) (l := l)
    (fun c hc => hA.equation _ (Submodule.subset_span ⟨c,hc,rfl⟩) l) hj.run.walk
  have he : (A.direction k * (effect J.word l - (N : ℤ)*effect w l) -
      (A.direction l * (effect J.word k - (N : ℤ)*effect w k) +
       A.stride l * effect J.word i + A.fee l * cost π.row J.word)).natAbs ≤ Chart.bound L := by
    unfold Chart.error at h
    rw [mul_sub,mul_left_comm _ (N : ℤ),ha,mul_sub,mul_left_comm (A.direction l) (N : ℤ)]
    convert h using 2
    ring
  have h' := Chart.combine he hA.pos (hA.small l) (hA.stride l) (hA.fee l)
    (Chart.cost_le hj.run hS.proper hS.small)
  rw [hj.run.effect_eq,add_comm,add_sub_cancel_right]
  refine le_trans h' ?_
  rw [drift,← mul_assoc,mul_comm _ (Chart.multiplier L)]
  apply Nat.mul_le_mul_left
  have hp := hS.positive
  have hm : L*L ≤ width J π i * (L*L) :=
    Nat.le_mul_of_pos_left _ (Nat.add_pos_left hp _)
  rw [mul_add]
  unfold width at *
  omega

end Peel
end VASS.Ordinary.Raw.Reward
