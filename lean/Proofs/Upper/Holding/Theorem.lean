import Proofs.Upper.Holding.Coverage

namespace VASS.Ordinary.Travel.Pricing

variable {d L M H R E W D m n q B C : ℕ} {I J K : Type}
  {t : Term d I J} {Q : Query d J} {b T : ℝ} {w u v f : List (Arc d)}
  {bs cs zs : List (List (Arc d))} {e y : Holding d}

namespace Holding

theorem conversion : Conversion := by
  intro d I J iI iJ t b T L R H B W D M m e ht hm he hn hc hl hr
  cases e with
  | pile => exact False.elim (hn trivial)
  | walk w N =>
    have hlow : Low t.query.guard (Raw.Terminal.marking t.query.base) w H := by
      by_contra h
      exact hn (fun _ => h)
    have hw : t.query.substitute m w := substitute_iff.mpr ⟨he.valid.1,he.sub⟩
    obtain ⟨bs,hg⟩ := low_groups t.query L H w ht.1 hw.1 hlow
    exact ⟨pile bs,hg.inventory.symm,Nat.zero_le _,Nat.zero_lt_one,
      hg.groups,hg.inventory.symm.subperm.trans he.sub,
      Term.protect ht hm hw hg hc hl hr⟩

end Holding

end VASS.Ordinary.Travel.Pricing
