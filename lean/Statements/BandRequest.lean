import Statements.PositionFlow

/-! WA (E.7) and E.5. The precision depends only on the small price
plan and the fixed structural data. The size cutoff for one band
may use its length, copy and request bounds. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Shorten
open scoped Classical

def factor (d j L : ℕ) := d * (14 + 17*L) + 3 + 5*j*L

def precision (d i j C L : ℕ) := threshold i C * factor d j L + 6

def Band.required (E : Band) (j : ℕ) :=
  E.scale * (1 + 2*E.budget + columns j E.edge * (E.requests*E.copies))

structure Band.Priced (E : Band) (d i j C : ℕ) : Prop where
  sized : E.Sized d
  scale : precision d i j C E.edge ≤ E.scale
  copies : E.copies = power C E.size
  requests : E.requests = Edits.count i j C E.edge E.size (weight i j E.edge)

variable {d : ℕ} {I K U : Type} [Fintype I] [Fintype K]

def original (D : K → Shorten.Slot d I) (A : I → U → ℤ)
    (W : Inventory d K U) (V : K → ℕ) :=
  normI (W.obs D A) + peakCharge V

def BandRequest : Prop :=
  ∀ {d : ℕ} {I K U : Type} [Fintype I] [Fintype K] (E : Band) (k h C : ℕ)
    (D : K → Shorten.Slot d I) (A : I → U → ℤ) (W : Inventory d K U)
    (V : K → ℕ) (Y : K → ℕ → Place d) (b : List (I → ℤ)), Table E k h D A W V Y b →
    PricePlan d k (Fintype.card (K × Fin d) + Fintype.card I) 0 E.edge C →
    E.Priced d (Fintype.card (K × Fin d)) (Fintype.card I) C →
    E.scale * failures E D W ≤ W.amount →
    E.required (Fintype.card I) * original D A W V < W.amount →
    Selected h (sites Y) (lots h D Y b) E.copies E.requests

end VASS.Ordinary.Travel.Pricing.Tiles
