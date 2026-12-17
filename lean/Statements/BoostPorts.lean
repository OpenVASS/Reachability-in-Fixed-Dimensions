import Statements.Comparison

/-! Removing equal stock from two variable ports. The new slack
is shared. Its old value need not have a small binary encoding. -/

namespace VASS.Ordinary.Raw

open Chain

def BoostPorts : Prop :=
  ∀ {d : ℕ} (J : Journey d) (i : Fin d) (n D M : ℕ)
    (f g : Row d) (b : ℤ),
    (∀ j, (f j).natAbs ≤ M) → (∀ j, (g j).natAbs ≤ M) → b.natAbs ≤ M →
    b ≤ Linear.read f J.start.stock + Linear.read g J.finish.stock →
    (∀ (x y : Stocking d) (m : ℕ) (w : List (Arc d)), b ≤ Linear.read f x + Linear.read g y →
      Run J.graph (boost (Journey.atStock J.start x) i m) w
        (boost (Journey.atStock J.finish y) i m) →
      Run J.graph (Journey.atStock J.start x) w (Journey.atStock J.finish y)) →
    HasPorts (inflate J i n) D → HasPorts J (D+M+d+4)

def ComparisonPorts : Prop :=
  ∀ {d : ℕ} (J : Journey d) (i j : Fin d) (p : Price d) (M D n : ℕ),
    i ≠ j → Comparison p J.graph i j M →
    (M ≤ p.level J.start → HasPorts (inflate J i n) D → HasPorts J (D+M+d+4)) ∧
    (p.level J.finish ≤ 0 → HasPorts (inflate J j n) D → HasPorts J (D+M+d+4))

end VASS.Ordinary.Raw
