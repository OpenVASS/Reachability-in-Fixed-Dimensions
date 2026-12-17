import Statements.BandEdit

/-! WA E.4 and CI §3. The lower endpoint determines all parameters
of a band. Fix the block before the copy and request bounds. The
upper endpoint is exactly the next lower endpoint. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Shorten

def blockSize (d s L m : ℕ) := s * (bases d L m + (m + L + 1))

def blockCount (d s L m b P R : ℕ) := s * ((types d L m b + 1) * (P*R+1))

def buildBand (d i j C L m : ℕ) : Band :=
  let s := precision d i j C L
  let b := blockSize d s L m
  let M := m + b + 1
  let R := Edits.power C M
  let P := Edits.count i j C L M (weight i j L)
  ⟨L,m,b,blockCount d s L m b P R,P,R,s⟩

def rounds (d i j C L : ℕ) := (d+1) * precision d i j C L

def series (d i j C L : ℕ) : ℕ → Band
  | 0 => buildBand d i j C L 1
  | t+1 => buildBand d i j C L (series d i j C L t).top

def Covers (d i j C L B : ℕ) :=
  ∀ t < rounds d i j C L, (series d i j C L t).top ≤ B ∧
    (series d i j C L t).required j ≤ B

def BandLoop : Prop :=
  ∀ {d : ℕ} {I K U : Type} [Fintype I] [Fintype K] (k C L B : ℕ)
    (D : K → Shorten.Slot d I) (A : I → U → ℤ) (W : Inventory d K U) (V : K → ℕ),
    1 ≤ L → PricePlan d k (Fintype.card (K × Fin d) + Fintype.card I) 0 L C →
    Covers d (Fintype.card (K × Fin d)) (Fintype.card I) C L B →
    (∀ a, (D a).Bounded (k+1) L) → (∀ i u, u ∈ W.extra → (A i u).natAbs ≤ L) →
    (∀ a, (D a).valid (W.word a) (V a)) → (∀ a, (D a).high (W.word a) B) →
    B * original D A W V < W.amount → Edited D A W V B

end VASS.Ordinary.Travel.Pricing.Tiles
