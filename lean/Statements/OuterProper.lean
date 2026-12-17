import Statements.OuterMiddle

/-! A proper middle contributes at most one interval of the
next rank whose affine entry level is unknown. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

namespace Outer

variable {d : ℕ}

structure Pending (F : Journey d) (A : Middle d) (H : Space d)
    (C : Finset (Stock d)) (L P M : ℕ) (s t : Chain d) : Prop where
  core : CoreData F A H L
  localSize : LocalBound A.core P
  basis : ∃ b, SpanLabel C A.core.graph b
  rank : cycleRank A.core.graph + 1 = dimension H
  sides : Surround F A H L M s t
  left : Ready H (L+M) s
  right : Ready H (L+M) t
  represents : (s.join ((visit A.core).join t)).Represents F.graph F.start F.finish
  leaves : (s.join ((visit A.core).join t)).size ≤ 3
  high : above (dimension H - 1) (s.join ((visit A.core).join t)) ≤ 3
  restore : ∀ K n,
    OrdinaryPart A.core.graph A.first A.last (cycleRank A.core.graph) K n →
    ∃ u, Chain.Ready K u ∧ above (dimension H - 1) u = 0 ∧
      (s.join (u.join t)).Represents F.graph F.start F.finish ∧
      (s.join (u.join t)).size ≤ n*(2*K+1)+2 ∧
      above (dimension H - 1) (s.join (u.join t)) ≤ 2

end Outer

def OuterProper : Prop :=
  ∃ a, ∀ {d L P X Y U : ℕ} (F : Journey d) (H : Space d) (A : Middle d)
    (J W V : Finset (Fin d)) (C : Finset (Stock d)) (D : ℕ → Finset (Space d)),
    SpanCatalogue d P C D → LocalBound F P → Framed F H L → d ≤ L →
    Responsive J H → W ⊆ J → V ⊆ J → A.Cut F W V X Y U →
    cycleSpace A.core.graph ≠ H →
    let M := elementary a (L+U)
    (cycleRank A.core.graph + 2 ≤ dimension H ∧
      ∃ s, Outer.Replacement F.graph F.start F.finish H (L+M) 3 2 s) ∨
    ∃ s t, Outer.Pending F A H C L P M s t

end VASS.Ordinary.Raw.Terminal
