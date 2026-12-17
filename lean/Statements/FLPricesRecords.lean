import Statements.TrackCost

/-! The original positions of an FL calculation remain present at
weight zero when omitted from the selected intervals. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Matrix Travel Travel.Pricing

structure PriceRecords (d dQuery n : ℕ) (J K : Type) where
  time : K → Fin n
  query : K → Query dQuery J
  map : K → Fin d → Arc dQuery → ℤ
  offset : K → ℝ
  multiplicity : K → ℝ
  scale : ℕ → ℝ
  price : ℕ → Fin d → ℝ
  sites : Finset (Fin d)
  stock : ℕ → Fin d → ℝ

namespace PriceRecords

variable {d dQuery n : ℕ} {J K : Type} (r : PriceRecords d dQuery n J K)

def pricedTerm (t : ℕ) (k : K) : Term dQuery (Fin d) J :=
  ⟨r.query k, r.map k, r.price t, r.offset k⟩

def active (t : ℕ) (k : K) := (r.time k : ℕ) = t ∧ 0 < r.scale t

def stockAt (t u : ℕ) (i : Fin d) : ℝ :=
  if i ∈ r.sites then r.scale t * r.stock u i else 0

variable [Fintype K]

noncomputable def movement (t : ℕ) (i : Fin d) : ℝ :=
  ∑ k, if (r.time k : ℕ) = t then r.multiplicity k * readings (r.map k) (r.query k).word i else 0

noncomputable def lengthAt (t : ℕ) : ℝ :=
  ∑ k, if (r.time k : ℕ) = t then r.multiplicity k * (r.query k).word.length else 0

noncomputable def costAt (t : ℕ) : ℝ :=
  ∑ k, if (r.time k : ℕ) = t then r.multiplicity k *
    (r.price t ⬝ᵥ readings (r.map k) (r.query k).word + r.offset k) else 0

structure Prepared (A : Data) : Prop where
  width : d < A.width
  full : 1 ≤ A.space
  weights : 0 ≤ r.multiplicity
  scales : 0 ≤ r.scale
  stocks : ∀ t ≤ n, ∀ i ∈ r.sites, 0 ≤ r.stock t i
  outside : ∀ t i, i ∉ r.sites → r.price t i = 0
  ready : ∀ k, (r.query k).Ready A.entry
  limited : ∀ k, Pricing.Limited (r.query k).graph (r.map k) A.entry
  guards : ∀ k, (r.query k).guard.card ≤ A.counters
  small : ∀ k, (r.query k).Small A.size
  tests : ∀ k, 0 < r.scale (r.time k) →
    (r.pricedTerm (r.time k) k).Ready A.entry A.power (1/2)
  balanced : ∀ t < n, ∀ i ∈ r.sites, r.stock (t+1) i - r.stock t i = r.movement t i

end PriceRecords

end VASS.Ordinary.Raw.Terminal.Redemption.FL
