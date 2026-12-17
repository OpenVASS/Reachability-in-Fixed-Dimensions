import Statements.PriceIntervals

/-! Nesting the independent site subdivisions in WA C.3.
Each site's inherited stock bound is constant between its cuts.
At a cut we protect both adjacent intervals of the cutting site. -/

namespace VASS.Ordinary.Travel.Pricing

open Finset Span
open scoped Classical

structure Layout (O : Type) where
  cut : O → ℕ → Prop
  peak : O → ℕ → ℝ

variable {O : Type}

namespace Layout

structure Regular (G : Layout O) (s : Span) (U : Finset O) : Prop where
  steady : ∀ i ∈ U, s.steady (G.cut i) (G.peak i)
  nonneg : ∀ i ∈ U, ∀ t ∈ s.times, 0 ≤ G.peak i t

noncomputable def sum (G : Layout O) (s : Span) (U : Finset O) :=
  ∑ i ∈ U, s.fee (G.cut i) (G.peak i)

noncomputable def cell (G : Layout O) (s : Span) (t : ℕ) (i : O) :=
  s.times.filter (fun a => label (G.cut i) t = label (G.cut i) a)

def Nested (G : Layout O) (s : Span) (U : Finset O) :=
  ∀ t ∈ s.times, ∀ i ∈ U, ∀ j ∈ U,
    G.cell s t i ⊆ G.cell s t j ∨ G.cell s t j ⊆ G.cell s t i

def Ordered (G : Layout O) (s : Span) (U : Finset O) :=
  ∀ t ∈ s.times, ∀ i ∈ U, ∀ j ∈ U,
    G.peak i t ≤ G.peak j t → G.cell s t i ⊆ G.cell s t j

def Depth (G : Layout O) (s : Span) (U : Finset O) (h : ℕ) :=
  ∀ t ∈ s.times, (U.image (G.cell s t)).card ≤ h

def Refines (H G : Layout O) (s : Span) (U : Finset O) :=
  ∀ i ∈ U, ∀ t ∈ s.links, G.cut i t → H.cut i t

def nest (G : Layout O) (U : Finset O) : Layout O :=
  { G with cut := fun i t => G.cut i t ∨ ∃ j ∈ U, G.cut j t ∧
      (G.peak i (t+1) ≤ G.peak j t ∨ G.peak i (t+1) ≤ G.peak j (t+1)) }

end Layout

def SiteNesting : Prop :=
  ∀ {O : Type} (s : Span) (U : Finset O) (G : Layout O), s.good → G.Regular s U →
    let H := G.nest U
    H.Regular s U ∧ H.Refines G s U ∧ H.peak = G.peak ∧ H.Ordered s U ∧ H.Nested s U ∧
      H.sum s U ≤ (1+2*U.card:ℝ) * G.sum s U

end VASS.Ordinary.Travel.Pricing
