import Statements.PositionChain

/-! WA E.5. Restrict the actual entry to the free sites, add the
retained stock changes, and charge both outer seams as well as all
internal seams. All charges here are integral. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset

variable {d : ℕ} {I : Type}

noncomputable def Place.kept (X : Place d) := (X.pool.bind Pattern.letters).toList

def Place.incoming (X : Place d) (x : Row d) (i : Fin d) :=
  if i ∈ X.free then x i else 0

noncomputable def Place.outgoing (X : Place d) (x : Row d) (i : Fin d) :=
  if i ∈ X.free then x i + effect X.kept i else 0

def jump (u v : ℕ → ℤ) (h t : ℕ) :=
  (if t < h then u t else 0) - if t = 0 then 0 else v (t-1)

def seams (u v : ℕ → ℤ) (h : ℕ) :=
  ∑ t ∈ range (h+1), (jump u v h t).natAbs

def incoming (E : Band) (x : Row d) (w : List (Arc d)) (Y : ℕ → Place d)
    (i : Fin d) (t : ℕ) := (Y t).incoming (E.entry x w t) i

noncomputable def outgoing (E : Band) (x : Row d) (w : List (Arc d)) (Y : ℕ → Place d)
    (i : Fin d) (t : ℕ) := (Y t).outgoing (E.entry x w t) i

def toll (E : Band) (M n a b : ℕ) :=
  E.scale * (2*M) + 12*n + 12*E.edge*(E.scale*a) + E.edge*(E.scale*b)

def PositionCharge : Prop :=
  ∀ {d : ℕ} {I : Type} (E : Band) (D : Shorten.Slot d I) (k : ℕ) (w : List (Arc d))
    (M h : ℕ) (Y : ℕ → Place d), Chain E D k w M Y → w.length < h * E.length →
    (∀ i, E.scale * seams (incoming E (initial D) w Y i) (outgoing E (initial D) w Y i) h ≤
      toll E M w.length (missed (E.clear D.guard) (initial D) w) (unused E h w Y)) ∧
    (∀ t i, incoming E (initial D) w Y i t ≤ (M:ℤ) ∧
      outgoing E (initial D) w Y i t ≤ (M + E.budget : ℕ)) ∧
    (∀ j, (reading (D.row j) w - ∑ t ∈ range h, reading (D.row j) (Y t).kept).natAbs ≤
      E.edge * unused E h w Y)

end VASS.Ordinary.Travel.Pricing.Tiles
