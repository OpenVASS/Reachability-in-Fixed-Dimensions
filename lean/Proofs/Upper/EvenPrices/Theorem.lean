import Proofs.Upper.EvenPrices.Credit

/-! Close HR §§3.1–3.2 conditional on the two local estimates. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}

theorem credit_from_prices : CreditFromPrices := by
  intro hi hl
  obtain ⟨c,_,hc⟩ := common_mixture hl
  obtain ⟨u,hu⟩ := exceptional_repair hi
  obtain ⟨f,hf⟩ := visit_preparation hi
  obtain ⟨g,hg⟩ := Credit.count_price u c
  refine ⟨g,fun w => ?_⟩
  obtain ⟨v,hv⟩ := Credit.ratio_price f c w
  exact ⟨v,Credit.optimize hc hu hf hg hv⟩

theorem geometric_optimization : GeometricOptimization :=
  fun hi hl => free_optimization hi (credit_from_prices hi hl)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

theorem even_from_prices : EvenFromPrices :=
  fun hi hl => even_from_optimization (Raw.Terminal.Redemption.Plain.HR.geometric_optimization hi hl)

end VASS.Ordinary
