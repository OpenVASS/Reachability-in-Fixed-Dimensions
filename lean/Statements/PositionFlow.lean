import Statements.PositionTotals

/-! WA E.5. All positions keep their place in the flow even if no
lot survives the frequency threshold. Each site's comparison stock
belongs only to its own return. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit Shorten
open scoped Classical

variable {d : ℕ} {I K U : Type}

noncomputable def flow (E : Band) (D : K → Shorten.Slot d I)
    (W : Shorten.Inventory d K U) (Y : K → ℕ → Place d) : Flow (K × Fin d) :=
  ⟨fun t ai => incoming E (initial (D ai.1)) (W.word ai.1) (Y ai.1) ai.2 t,
   fun t ai => outgoing E (initial (D ai.1)) (W.word ai.1) (Y ai.1) ai.2 t⟩

variable [Fintype K]

noncomputable def failures (E : Band) (D : K → Shorten.Slot d I)
    (W : Shorten.Inventory d K U) :=
  ∑ a, missed (E.clear (D a).guard) (initial (D a)) (W.word a)

def cap (E : Band) (V : K → ℕ) := (∑ a, V a) + E.budget

def PositionFlow : Prop :=
  ∀ {d : ℕ} {I K U : Type} [Fintype I] [Fintype K] (E : Band) (k h : ℕ)
    (D : K → Shorten.Slot d I) (A : I → U → ℤ) (W : Shorten.Inventory d K U)
    (V : K → ℕ) (Y : K → ℕ → Place d) (b : List (I → ℤ)), Table E k h D A W V Y b →
    (flow E D W Y).Fits h (sites Y) (items h D Y b) (fun _ => 1) (cap E V) ∧
    E.scale * (flow E D W Y).charge h ≤
      ((d * toll E (∑ a, V a) W.amount (failures E D W) (lostUnits E h W Y b) : ℕ) : ℝ)

end VASS.Ordinary.Travel.Pricing.Tiles
