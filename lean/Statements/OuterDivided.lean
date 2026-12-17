import Statements.OuterGroups

/-! In a divided scan charge each nonempty thin part separately.
An empty part contributes only an identity bridge. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

namespace Outer

variable {d : ℕ}

def sideCount : List (Arc d) → ℕ
  | [] => 0
  | _ :: _ => 1

structure ThinSide (F : Journey d) (x : Config d) (w : List (Arc d)) (y : Config d)
    (H : Space d) (L K : ℕ) (s : Chain d) : Prop where
  child : Child F H L K s
  empty : w = [] → s = .bridge x.stock x.stock
  replacement : Replacement F.graph x y H K 1 (sideCount w) s

end Outer

def OuterDivided : Prop :=
  ∃ a, ∀ {d L U : ℕ} (F : Journey d) (H : Space d) (J : Finset (Fin d)),
    d ≤ L → Framed F H L → Responsive J H →
    let K := elementary a (L+U)
    (∀ u v z, F.word = u ++ v → Run F.graph F.start u z → Run F.graph z v F.finish →
      Thin F.graph J F.start u U → Thin F.graph J z v U →
      ∃ s t, Outer.ThinSide F F.start u z H L K s ∧ Outer.ThinSide F z v F.finish H L K t ∧
        s.last = t.first ∧ Outer.Replacement F.graph F.start F.finish H K 2
          (Outer.sideCount u + Outer.sideCount v) (s.join t)) ∧
    (Divided F J U → ∃ s, Outer.Replacement F.graph F.start F.finish H K 2 2 s)

end VASS.Ordinary.Raw.Terminal
