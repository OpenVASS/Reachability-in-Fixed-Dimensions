import Statements.JobDebits

/-! WA (C.1) for a fixed band satisfying the failed-cut and size
tests. The split is on the original edge and label inventories. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Shorten
open scoped Classical

variable {d : ℕ} {K I U : Type}

def Edited [Fintype K] (D : K → Shorten.Slot d I) (A : I → U → ℤ)
    (W : Inventory d K U) (V : K → ℕ) (B : ℕ) :=
  ∃ y f, W.splits y f ∧ 1 ≤ f.amount ∧ f.amount ≤ B ∧ f.obs D A = 0 ∧
    ∀ a, (D a).valid (y.word a) (V a + B)

def BandEdit : Prop :=
  ∀ {d : ℕ} {I K U : Type} [Fintype I] [Fintype K] (E : Band) (k C : ℕ)
    (D : K → Shorten.Slot d I) (A : I → U → ℤ) (W : Inventory d K U) (V : K → ℕ),
    PricePlan d k (Fintype.card (K × Fin d) + Fintype.card I) 0 E.edge C →
    E.Priced d (Fintype.card (K × Fin d)) (Fintype.card I) C →
    (∀ a, (D a).Bounded (k+1) E.edge) → (∀ i u, u ∈ W.extra → (A i u).natAbs ≤ E.edge) →
    (∀ a, (D a).valid (W.word a) (V a)) → (∀ a, (D a).high (W.word a) E.top) →
    E.scale * failures E D W ≤ W.amount →
    E.required (Fintype.card I) * original D A W V < W.amount →
      Edited D A W V (E.required (Fintype.card I))

end VASS.Ordinary.Travel.Pricing.Tiles
