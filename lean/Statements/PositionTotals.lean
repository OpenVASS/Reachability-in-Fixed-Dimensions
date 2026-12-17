import Statements.PositionLots

/-! The aggregate length and observation rows supplied to WA Lemma E.
Retained occurrences have unit multiplicity, including when multiple
copies have identical projected bases and inventories. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d : ℕ} {I K U : Type}

noncomputable def items (h : ℕ) (D : K → Shorten.Slot d I)
    (Y : K → ℕ → Place d) (b : List (I → ℤ)) (u : Index h Y b) :=
  (lots h D Y b u).item

variable [Fintype K]

def volume (h : ℕ) (Y : K → ℕ → Place d) (b : List (I → ℤ)) :=
  (∑ a, ∑ t ∈ range h, covered (Y a t).pool) + b.length

def lostUnits (E : Band) (h : ℕ) (W : Shorten.Inventory d K U)
    (Y : K → ℕ → Place d) (b : List (I → ℤ)) :=
  (∑ a, unused E h (W.word a) (Y a)) + (W.extra.length - b.length)

noncomputable def observed (h : ℕ) (D : K → Shorten.Slot d I)
    (Y : K → ℕ → Place d) (b : List (I → ℤ)) (j : I) :=
  (∑ a, ∑ t ∈ range h, reading ((D a).row j) (Y a t).kept) + total b j

def PositionTotals : Prop :=
  ∀ {d : ℕ} {I K U : Type} [Fintype I] [Fintype K] (E : Band) (k h : ℕ)
    (D : K → Shorten.Slot d I) (A : I → U → ℤ) (W : Shorten.Inventory d K U)
    (V : K → ℕ) (Y : K → ℕ → Place d) (b : List (I → ℤ)), Table E k h D A W V Y b →
    (∑ u, (items h D Y b u).length) = (volume h Y b : ℝ) ∧
    volume h Y b + lostUnits E h W Y b = W.amount ∧
    (∀ j, net (items h D Y b) (fun _ => 1) j = (observed h D Y b j : ℝ)) ∧
    ∀ j, (W.obs D A j - observed h D Y b j).natAbs ≤ E.edge * lostUnits E h W Y b

end VASS.Ordinary.Travel.Pricing.Tiles
