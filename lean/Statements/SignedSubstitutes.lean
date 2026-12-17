import Statements.SignedJob
import Statements.FLInventory

/-! FE §4.1 on a local graph. The observation map uses
zero updates outside O. The size multiplier for an encoded
word depends only on the entry parameter L. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Retain

variable {d n P : ℕ}

abbrev Tests (d P : ℕ) := (Fin d ⊕ Fin d) ⊕ Fee d P

def axes (O : Finset (Fin d)) (i : Fin d) (e : Arc (d+1)) : ℤ :=
  if i ∈ O then Pricing.Inventory.lift (fun a => a.change i) e else 0

def overhead (L : ℕ) := 1+L*L

structure Coded (S : Positions d n P) (D L : ℕ) (O : Finset (Fin d)) (l : Fin n)
    (u : List (Arc d)) (C : Pricing.Query (d+1) (Tests d P)) : Prop where
  ready : C.Ready L
  limited : Pricing.Limited C.graph (axes O) L
  length : C.word.length ≤ overhead L * u.length
  change : Pricing.readings (axes O) C.word = mask O (liftRow (effect u))
  substitute : ∀ r y, C.substitute r y →
    ∃ v, allowed S D l v ∧ v.length ≤ r*u.length ∧ v.length ≤ y.length ∧
      Pricing.readings (axes O) y = mask O (liftRow (effect v)) ∧
      ∀ j, spent S.letter [liftRow (effect v)] j ≤ r * spent S.letter [liftRow (effect u)] j

def SignedSubstitutes : Prop :=
  ∃ c, ∀ d P D, d ≤ D → P ≤ D+1 →
    ∃ L ≤ elementary c (D+1), 1 ≤ L ∧ d+1 ≤ L ∧ Fintype.card (Tests d P) ≤ L ∧
      ∀ {n : ℕ} (S : Positions d n P) (O : Finset (Fin d)) (l : Fin n) (u : List (Arc d)),
        S.Valid → BoundUpdates S.graph D → allowed S D l u → ∃ C, Coded S D L O l u C

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
