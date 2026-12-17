import Statements.MixedPair
import Proofs.Upper.MixedRoute.Trim

/-! At threshold r, keep visits of rank r intact. Only the lower visits need a component split. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d r b L K N P M U l n : ℕ} {F : Journey d} {H : Space d} {s : Chain d}
  {e : Entry} {j : Job d} {R : Journey d → Prop}

def LowerAt (r : ℕ) (F : Journey d) (N : ℕ) :=
  ∃ s : Chain d, Chain.Ready N s ∧ s.Represents F.graph F.start F.finish ∧
    Chain.above r s = 0 ∧ s.size ≤ N

theorem LowerAt.mono (ht : LowerAt r F K) (hle : K ≤ N) : LowerAt r F N := by
  obtain ⟨t,hv,hr,he,hl⟩ := ht
  exact ⟨t,hv.mono hle,hr,he,hl.trans hle⟩

theorem lower_of_part {H : Space d}
    (ht : Outer.OrdinaryPart F.graph F.start F.finish (dimension H) K n)
    (hh : dimension H = r) (hk : K ≤ N) (hn : n*(2*K+1) ≤ N) : LowerAt r F N := by
  obtain ⟨t,hv,hr,he,hl⟩ := ht
  rw [hh] at he
  exact ⟨t,hv.mono hk,hr,he,hl.trans hn⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
