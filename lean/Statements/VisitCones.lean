import Statements.FailedSelection
import Mathlib.Data.Fintype.Powerset

/-! The alphabet of possible restoring effects on an individual visit.
A letter records all bounded balanced inventories by effect only.
The alphabet depends on the individual graph bound and dimension. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}


def columnBound (d L : ℕ) := blockSize d L L * L

abbrev Letter (d L : ℕ) := Finset (Fin d → Fin (2*columnBound d L+1))

def Letter.row {d L : ℕ} (a : Fin d → Fin (2*columnBound d L+1)) : Row d :=
  fun i => (a i).val - (columnBound d L : ℤ)

def Letter.generates (C : Letter d L) (v : Stock d) :=
  ∃ a ∈ C, liftRow (Letter.row (L := L) a) = v

def Letter.admits (C : Letter d L) := Conic C.generates

def Letter.represents (C : Letter d L) (G : List (Arc d)) (J : Journey d) (W : Finset (Fin d)) :=
  (∀ v, C.generates v ↔ ∃ w, Block J.graph W (blockSize d L L) w ∧ liftRow (effect w) = v) ∧
  ∀ p, J.instanceOf.control p → ∀ α v,
    (Offers G W p α v → C.admits v) ∧
    (C.admits v → Committed J.graph W ∅ p α (visitCap d L L) v)

def VisitCones : Prop :=
  ∃ c, ∀ d L,
    Fintype.card (Letter d L) = 2^((2*columnBound d L+1)^d) ∧
    Fintype.card (Letter d L) + L + visitCap d L L ≤ elementary c (d+L) ∧
    ∀ (G : List (Arc d)) (J : Journey d) (W : Finset (Fin d)),
    Slot G J → J.graph.length ≤ L → BoundUpdates J.graph L →
    ∃ C : Letter d L, C.represents G J W

end VASS.Ordinary.Raw.Terminal
