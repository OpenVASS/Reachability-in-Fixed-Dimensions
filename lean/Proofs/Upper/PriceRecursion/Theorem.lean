import Proofs.Upper.PriceRecursion.Cost

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten

variable {d k i j n o p L B C D E M H R q r a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}

open CI

theorem price_recursion : PriceRecursion := by
  intro hp hs
  obtain ⟨a,ha⟩ := layers hp hs
  obtain ⟨c,hc⟩ := CI.paid a
  refine ⟨c+1,by omega,?_⟩
  intro L hL d i j hd hi hj
  have he (x : ℕ) : x ≤ elementary a x := (Nat.le_add_right x a).trans (elementary_ge _ _)
  have hz : 1 ≤ cap a L := hL.trans (iterate_nat_le he (Nat.zero_le _) L)
  have hn : 2*d+1 ≤ 2*L+1 := by omega
  have ht := ha d d (cap a L) hz L hd (iterate_nat_le he hn L)
  obtain ⟨C,h,h'⟩ := ht L le_rfl i j L hi hj le_rfl
  have hm : expanded a (cap a L) (2*d+1) L ≤ CI.amount a L :=
    iterate_nat_le he (Nat.pow_le_pow_right hz hn) L
  exact ⟨C,((h.trans hm).trans (hc L)).trans (envelope.mono (Nat.le_succ c) L),h'⟩

end VASS.Ordinary.Travel.Pricing
