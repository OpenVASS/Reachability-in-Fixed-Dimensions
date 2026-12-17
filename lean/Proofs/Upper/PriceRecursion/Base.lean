import Statements.PriceRecursion
import Proofs.Upper.PowerCutoff.Theorem
import Proofs.Upper.Accounting.Uniform
import Proofs.Upper.Shortening.Theorem
import Proofs.Upper.NativeGrowth.Elementary
import Proofs.Upper.SelectionPart.Cost

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

theorem Enough.ge (h : Enough a f) (x : ℕ) : x ≤ f x :=
  ((Nat.le_add_right x a).trans (elementary_ge a x)).trans (h.step x)

theorem Enough.smaller (h : Enough a f) (hb : b ≤ a) : Enough b f :=
  ⟨h.mono,fun x => (Budget.elementary_index hb x).trans (h.step x)⟩

theorem Enough.next (h : Enough a f) (hq : q ≤ x) : elementary a q ≤ f x :=
  (elementary_mono a hq).trans (h.step x)

theorem Enough.iterated (h : Enough a f) (hn : 1 ≤ n) : Enough a (f^[n]) :=
  ⟨iterate_nat_mono h.mono _,fun x => (h.step x).trans (iterate_nat_le h.ge hn x)⟩

theorem ShortAt.raise (h : ShortAt d k q f) (he : ∀ x, f x ≤ g x) : ShortAt d k q g := by
  intro x hx l L hl hL
  obtain ⟨B,H,hb,hh,hs⟩ := h x hx l L hl hL
  exact ⟨B,H,hb.trans (he x),hh.trans (he x),hs⟩

theorem PriceAt.raise (h : PriceAt d k q f) (he : ∀ x, f x ≤ g x) : PriceAt d k q g := by
  intro x hx i j L hi hj hL
  obtain ⟨C,hc,hp⟩ := h x hx i j L hi hj hL
  exact ⟨C,hc.trans (he x),hp⟩

theorem zero_bound : ∃ a, ∀ d q, ShortAt d 0 q (elementary a) := by
  let s := (id : ℕ → ℕ)
  have h := elementary_start s
  have hl := h.add (.const 2)
  have hh := (((Within.const 0).add ((Within.const 2).mul h)).add (.const 8))
  obtain ⟨a,ha⟩ := (h.add (.const 1)).mul (hl.pow ((Within.const 2).pow hh))
  refine ⟨a,?_⟩
  intro d q x hx l L he hL
  refine ⟨baseSize l L,0,?_,Nat.zero_le _,zero_counters d l L⟩
  refine le_trans ?_ (ha x)
  change baseSize l L ≤ (x+1) * (x+2)^(2^(0+2*x+8))
  have hl' : l+1 ≤ x+1 := Nat.succ_le_succ (he.trans hx)
  calc
    _ ≤ ∑ _ ∈ Finset.range (l+1), (x+2)^(2^(0+2*x+8)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      exact (((Thin.basic (h:=0) (by omega : 2 ≤ x+2) (by omega : L+1 ≤ x+2)).chunk
        (d:=i)).mono (by omega : 0+2*i+8 ≤ 0+2*x+8)).size
    _ ≤ _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]; gcongr

end CI

end VASS.Ordinary.Travel.Pricing
