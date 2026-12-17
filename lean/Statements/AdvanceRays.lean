import Statements.AdvanceSupport
import Statements.RealRays

/-! Simultaneous stock plans from small integral generators.
The decomposition preserves feasibility at each cut, all physical
changes and the exact sums of absolute changes. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

def SmallColumns (C : I → Stock d → Prop) (M : ℕ) :=
  ∀ i v, C i v → ∃ a : Fin d → ℤ, (∀ j, (a j).natAbs ≤ M) ∧ liftRow a = v

def rayCost (d n M : ℕ) :=
  let w := (n+1)*d
  (n+1) * box (w + 2*w) (2*w) ((n+1)*(M+1))

structure SmallPlan (T : Finset (Fin d)) (B : ℕ) (x : Stock d) (p : List (Stock d)) : Prop where
  height : ∀ u, u <+: p → ∀ i ∈ T, ∃ n : ℕ, n ≤ B ∧ x i + u.sum i = n
  cost : ∀ i, expense p i ≤ B

inductive Blend (f : X → I) (C : I → Stock d → Prop) (T : Finset (Fin d)) (B : ℕ)
    (cs : List X) : Stock d → List (Stock d) → Prop
  | small {x p} : Assigned f C cs p → SmallPlan T B x p → Blend f C T B cs x p
  | scale {x p} {α : ℝ} : 0 ≤ α → Blend f C T B cs x p →
      Blend f C T B cs (α • x) (scaled α p)
  | add {x y p q r} : Blend f C T B cs x p → Blend f C T B cs y q →
      Together p q r → expense r = expense p + expense q → Blend f C T B cs (x+y) r

def AdvanceRays : Prop :=
  ∀ {d : ℕ} {X I : Type} (f : X → I) (C : I → Stock d → Prop)
    (T : Finset (Fin d)) (M : ℕ) (cs : List X) (x : Stock d) (p : List (Stock d)),
    SmallColumns C M → Assigned f C cs p → (∀ i, 0 ≤ x i) → Paid T x p →
    Blend f C T (rayCost d cs.length M) cs x p

end VASS.Linear.Ledger
