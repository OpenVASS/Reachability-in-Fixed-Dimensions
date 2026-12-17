import Statements.PeakPayment

/-! A single additional projected change may occur at a chosen pooled
position. The stock calculation uses its projected effect only. It does
not require the difference of two cone elements to lie in the cone. -/

namespace VASS.Linear.Ledger

open Ordered Selection

noncomputable def cushion {d : ℕ} (y v : Stock d) : Stock d :=
  fun i => min (y i) (y i + v i)

def LargePayment : Prop :=
  ∃ c, ∀ d n M : ℕ,
    let E := Ordinary.elementary c (d+n+M)
    2 ≤ E ∧ ∀ {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
      (T R D : Finset (Fin d)) (cs ds es vs : List X) (y h δ : Stock d)
      (w a b p q v : List (Stock d)) (α s C₁ C₂ : ℝ),
      D ⊆ R → R ⊆ T → Greedy.Uses f S cs → Greedy.Full f S es →
      Assigned f C ds a → Assigned f C es b → Assigned f C cs p → Assigned f C es q →
      Paid R y (w++a++b) → (∀ u ∈ p, ∀ i ∈ D, u i ≤ 0) →
      (∀ k : ℕ, ∀ i ∈ D,
        0 ≤ (y+(w++a).sum) i + (b.take k).sum i + p.sum i + (q.take k).sum i) →
      SmallColumns C M → vs.length ≤ n → Greedy.Uses f S vs →
      Greedy.Complete f S T.card ds → Assigned f C vs v → Paid T h v →
      0 ≤ α → α ≤ 1 → mass R h ≤ s →
      travel Finset.univ (w++a++b) ≤ C₁*s → travel Finset.univ (p++q) ≤ C₂*s →
      (∀ i ∈ R, δ i = 0) →
      (∀ i ∈ T, h i = (y+(w++a++b++p++q).sum+δ) i) →
      (∀ i ∈ T \ R, (C₁+C₂)*s + α*h i ≤ y i ∧ 2*((C₁+C₂)*s) + α*h i ≤ h i) →
      (∀ i ∈ R \ D, ∃ u, u <+: v ∧ E * (E*C₂+1)*s ≤ α * (h i + u.sum i)) →
      ∃ r t a' b', Advance f C T (α • lending T R h) h vs ds v r t ∧
        Middle f C T ds es (cushion y δ) h w a b p q r v t a' b' ∧
        ∀ (u z : List (Stock d)), Preserves [δ] u → Together (a'++b') u z →
          Paid T y (w++z++t) ∧
            Preserves (w++a++b++p++q++[δ]++v) (w++z++t)

end VASS.Linear.Ledger
