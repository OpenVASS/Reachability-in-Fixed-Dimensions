import Statements.MovingPrices

/-! WA C.3–C.9. Times in a span form a half-open interval.
A separator z(t) is the cut immediately after time t.
Charges are attached to maximal intervals with no interior separator. -/

namespace VASS.Ordinary.Travel.Pricing

open Finset

@[ext]
structure Span where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

namespace Span

def good (s : Span) := s.lo < s.hi
def times (s : Span) := Ico s.lo s.hi
def links (s : Span) := Ico s.lo (s.hi-1)
def last (s : Span) := s.hi-1
def inside (r s : Span) := s.lo ≤ r.lo ∧ r.hi ≤ s.hi
def total (s : Span) (f : ℕ → ℝ) := ∑ t ∈ s.times, f t
def whole (s : Span) (z : ℕ → Prop) := ∀ t ∈ s.links, ¬z t

def block (s : Span) (z : ℕ → Prop) (r : Span) :=
  r.good ∧ r.inside s ∧ r.whole z ∧ (r.lo = s.lo ∨ z (r.lo-1)) ∧
    (r.hi = s.hi ∨ z r.last)

noncomputable def parts (s : Span) (z : ℕ → Prop) : Finset Span := by
  classical
  exact ((s.times ×ˢ s.times).image fun p => (⟨p.1,p.2+1⟩ : Span)).filter (s.block z)

noncomputable def label (z : ℕ → Prop) (t : ℕ) : ℕ := by
  classical
  exact ((range t).filter z).card

def divides (s : Span) (P : Finset Span) :=
  (∀ r ∈ P, r.good ∧ r.inside s) ∧ ∀ t ∈ s.times, ∃! r, r ∈ P ∧ t ∈ r.times

noncomputable def fee (s : Span) (z : ℕ → Prop) (f : ℕ → ℝ) :=
  ∑ r ∈ s.parts z, f r.lo

def steady (s : Span) (z : ℕ → Prop) (f : ℕ → ℝ) :=
  ∀ t ∈ s.links, ¬z t → f t = f (t+1)

end Span

open Span

open scoped Classical

def PriceIntervals : Prop :=
  ∀ (s : Span) (z : ℕ → Prop), s.divides (s.parts z) ∧
    (∀ f : ℕ → ℝ, (∑ r ∈ s.parts z, r.total f) = s.total f) ∧
    (∀ f : ℕ → ℝ, s.good →
      s.fee z f = f s.lo + ∑ t ∈ s.links, if z t then f (t+1) else 0) ∧
    (∀ f : ℕ → ℝ, s.good → s.steady z f →
      s.fee z f = f s.last + ∑ t ∈ s.links, if z t then f t else 0)

end VASS.Ordinary.Travel.Pricing
