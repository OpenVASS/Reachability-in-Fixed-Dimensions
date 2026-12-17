import Statements.MiddlePayment
import Statements.PartialAdvance

/-! Quantitative payment on a retained interval. Every peak is measured
on the original suffix. Neither the length of the retained prefix nor
the number of its simultaneous changes enters the supply factor. -/

namespace VASS.Linear.Ledger

open Ordered Selection

def PeakPayment : Prop :=
  ∃ c, ∀ d n M : ℕ,
    let E := Ordinary.elementary c (d+n+M)
    2 ≤ E ∧ ∀ {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
      (T R D : Finset (Fin d)) (cs ds es vs : List X) (x h : Stock d)
      (w a b p q v : List (Stock d)) (α s C₁ C₂ : ℝ),
      D ⊆ R → R ⊆ T → Greedy.Uses f S cs → Greedy.Full f S es →
      Assigned f C ds a → Assigned f C es b → Assigned f C cs p → Assigned f C es q →
      Paid R x (w++a++b) → (∀ u ∈ p, ∀ i ∈ D, u i ≤ 0) →
      (∀ k : ℕ, ∀ i ∈ D,
        0 ≤ (x+(w++a).sum) i + (b.take k).sum i + p.sum i + (q.take k).sum i) →
      SmallColumns C M → vs.length ≤ n → Greedy.Uses f S vs →
      Greedy.Complete f S T.card ds → Assigned f C vs v → Paid T h v →
      0 ≤ α → α ≤ 1 → mass R h ≤ s →
      travel Finset.univ (w++a++b) ≤ C₁*s → travel Finset.univ (p++q) ≤ C₂*s →
      (∀ i ∈ T \ R, (C₁+C₂)*s + α*h i ≤ x i) →
      (∀ i ∈ R \ D, ∃ u, u <+: v ∧ E * (E*C₂+1)*s ≤ α * (h i + u.sum i)) →
      ∃ r t a' b', Advance f C T (α • lending T R h) h vs ds v r t ∧
        Middle f C T ds es x h w a b p q r v t a' b'

end VASS.Linear.Ledger
