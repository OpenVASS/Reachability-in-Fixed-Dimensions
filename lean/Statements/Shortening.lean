import Statements.Residual

/-! WA (C.1). Each word has its own return graph and inventory block.
The remaining variables are occurrences in a list with arbitrary labels.
Only the row count and number of word slots use the structural bound l. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d : ℕ} {I K U : Type}

structure Slot (d : ℕ) (I : Type) where
  graph : List (Arc d)
  guard : Finset (Fin d)
  base : Config d
  row : I → Arc d → ℤ

def Slot.valid (D : Slot d I) (w : List (Arc d)) (M : ℕ) :=
  Return D.graph D.guard D.guard (Raw.Terminal.marking D.base) D.base.pc w ∧
    Below D.guard (Raw.Terminal.marking D.base) w M

def Slot.high (D : Slot d I) (w : List (Arc d)) (H : ℕ) :=
  w ≠ [] → ¬ Low D.guard (Raw.Terminal.marking D.base) w H

structure Slot.Bounded (D : Slot d I) (k L : ℕ) : Prop where
  counters : D.guard.card ≤ k
  length : D.graph.length ≤ L
  updates : BoundUpdates D.graph L
  rows : Limited D.graph D.row L

structure Inventory (d : ℕ) (K U : Type) where
  word : K → List (Arc d)
  extra : List U

def Inventory.amount [Fintype K] (n : Inventory d K U) :=
  (∑ a, (n.word a).length) + n.extra.length

def Inventory.obs [Fintype K] (n : Inventory d K U) (D : K → Slot d I)
    (A : I → U → ℤ) (i : I) :=
  (∑ a, reading ((D a).row i) (n.word a)) + (n.extra.map (A i)).sum

def Inventory.splits (n y f : Inventory d K U) :=
  (∀ a, (y.word a ++ f.word a).Perm (n.word a)) ∧
    (y.extra ++ f.extra).Perm n.extra

def normI [Fintype I] (v : I → ℤ) := ∑ i, (v i).natAbs

def peakCharge [Fintype K] (M : K → ℕ) := 1 + ∑ a, (1 + M a)

def Shortening (d k l L B H : ℕ) : Prop :=
  ∀ {I K U : Type} [Fintype I] [Fintype K],
    Fintype.card I ≤ l → Fintype.card K ≤ l →
    ∀ (D : K → Slot d I) (A : I → U → ℤ) (n : Inventory d K U) (M : K → ℕ),
      (∀ a, (D a).Bounded k L) → (∀ i u, u ∈ n.extra → (A i u).natAbs ≤ L) →
      (∀ a, (D a).valid (n.word a) (M a)) →
      (∀ a, (D a).high (n.word a) H) →
      B * (normI (n.obs D A) + peakCharge M) < n.amount →
        ∃ y f, n.splits y f ∧ 1 ≤ f.amount ∧ f.amount ≤ B ∧ f.obs D A = 0 ∧
          ∀ a, (D a).valid (y.word a) (M a + B)

def baseSize (l L : ℕ) := ∑ i ∈ Finset.range (l+1), Linear.chunkSize i (L+1)

def ZeroCounters : Prop := ∀ d l L, Shortening d 0 l L (baseSize l L) 0

end VASS.Ordinary.Travel.Pricing.Shorten
