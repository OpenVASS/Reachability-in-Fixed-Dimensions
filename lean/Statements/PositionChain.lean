import Statements.PositionEdit

/-! WA E.4–E.5. One list per original return. A common horizon can
be used for all the lists, including empty ones, by taking empty
positions after each word. Only the guards constrain the debits. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Shorten

variable {d : ℕ} {I : Type}

def Band.pre (E : Band) (w : List (Arc d)) (t : ℕ) := w.take (t*E.length)

def Band.piece (E : Band) (w : List (Arc d)) (t : ℕ) :=
  (w.drop (t*E.length)).take E.length

def Band.entry (E : Band) (x : Row d) (w : List (Arc d)) (t : ℕ) :=
  x + effect (E.pre w t)

def startPC (q : ℕ) : List (Arc d) → ℕ
  | [] => q
  | a::_ => a.src

def Band.pc (E : Band) (q : ℕ) (w : List (Arc d)) (t : ℕ) :=
  startPC q (w.drop (t*E.length))

def initial (D : Shorten.Slot d I) := Raw.Terminal.marking D.base

structure Chain (E : Band) (D : Shorten.Slot d I) (k : ℕ) (w : List (Arc d))
    (M : ℕ) (Y : ℕ → Place d) : Prop where
  sized : E.Sized d
  graph : D.Bounded (k+1) E.edge
  valid : D.valid w M
  ready : ∀ t, (Y t).Ready E D.graph D.guard k (E.pc D.base.pc w t)
    (E.entry (initial D) w t) (E.piece w t) (E.pc D.base.pc w (t+1))

def unused (E : Band) (h : ℕ) (w : List (Arc d)) (Y : ℕ → Place d) :=
  ∑ t ∈ range h, (Y t).unused (E.piece w t)

def removals (jobs : ℕ → List (Action d)) (h : ℕ) :=
  (List.range h).flatMap fun t => (jobs t).flatMap Action.erased

structure Certified (E : Band) (D : Shorten.Slot d I) (h : ℕ) (Y : ℕ → Place d)
    (jobs : ℕ → List (Action d)) (debt : ℕ → Row d) : Prop where
  allowed : ∀ t < h, (Y t).Allows E D.graph D.guard (jobs t)
  safe : ∀ t < h, (Y t).Safe E D.guard (debt t)
  start : ∀ i ∈ D.guard, debt 0 i = 0
  finish : ∀ i ∈ D.guard, debt h i = 0
  step : ∀ t < h, ∀ i ∈ D.guard, debt (t+1) i =
    debt t i + effect ((jobs t).flatMap Action.erased) i

def PositionChain : Prop :=
  ∀ {d : ℕ} {I : Type} (E : Band) (D : Shorten.Slot d I) (k : ℕ) (w : List (Arc d))
    (M H h : ℕ), E.Sized d → D.Bounded (k+1) E.edge → D.valid w M → D.high w H →
    E.top ≤ H → w.length < h * E.length →
    ∃ Y, Chain E D k w M Y ∧
      E.scale * unused E h w Y ≤ E.scale * missed (E.clear D.guard) (initial D) w +
        2 * w.length + E.scale * E.length ∧
      ∀ jobs debt, Certified E D h Y jobs debt →
        ∃ y, D.valid y (M + 2*E.budget) ∧ (y ++ removals jobs h).Perm w

end VASS.Ordinary.Travel.Pricing.Tiles
