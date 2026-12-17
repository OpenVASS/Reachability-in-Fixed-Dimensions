import Statements.Geometry

/-!
GC §2. A finite catalogue contains all simple-cycle effects, seen as
vectors in the common direction space. A group is an interval whose
restrictions are positive multiples of the representative's price.
-/

namespace VASS.Linear.Grouping
open Ordered

variable {d s : ℕ}

def Aligned (H : Space d) (f g : Price d) := ∃ t : ℝ, 0 < t ∧ Scale H f g t

def zeroSpan (Z : Set (Stock d)) (f : Price d) :=
  Submodule.span ℝ {x ∈ Z | evaluate f x = 0}

def band (H : Space d) (f : Fin s → Price d) (i : Fin s) :=
  {k | Aligned H (f i) (f k)}

def Full (H : Space d) (Z : Set (Stock d)) (f : Price d) :=
  (Mixed H f ∧ dimension (zeroSpan Z f) + 1 = dimension H) ∨
  ((Above H f ∨ Below H f) ∧ dimension (faceSpace H f) + 1 = dimension H)

def Lower (H : Space d) (Z : Set (Stock d)) (f : Price d) :=
  (Mixed H f ∧ dimension (zeroSpan Z f) + 2 ≤ dimension H) ∨
  ((Above H f ∨ Below H f) ∧ dimension (faceSpace H f) + 2 ≤ dimension H)

structure Catalogue (H : Space d) (C : Finset (Stock d))
    (Z : Fin s → Set (Stock d)) (f : Fin s → Price d) : Prop where
  positive : Positive H
  active : ∀ i, Active H (f i)
  members : ∀ i, Z i ⊆ H
  listed : ∀ i, Z i ⊆ C
  order : ∀ i j, i ≤ j → Increasing H (f i) (f j)

structure Groups (H : Space d) (C : Finset (Stock d))
    (Z : Fin s → Set (Stock d)) (f : Fin s → Price d) (S : Finset (Fin s)) : Prop where
  count : S.card ≤ C.card.choose (dimension H - 1) + 2
  full : ∀ i ∈ S, Full H (Z i) (f i)
  intervals : ∀ i ∈ S, (band H f i).OrdConnected
  disjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (band H f i) (band H f j)
  spaces : ∀ i ∈ S, Positive (wall H (f i)) ∧ dimension (wall H (f i)) + 1 = dimension H
  same : ∀ i ∈ S, ∀ j ∈ band H f i, wall H (f i) = wall H (f j) ∧
    (Mixed H (f i) → ∀ x ∈ H, evaluate (f i) x = evaluate (f j) x)
  cover : ∀ j, (∃ i ∈ S, j ∈ band H f i) ∨ Lower H (Z j) (f j)

def GroupCount : Prop :=
  ∀ {d s : ℕ} (H : Space d) (C : Finset (Stock d)) (Z : Fin s → Set (Stock d))
    (f : Fin s → Price d), Catalogue H C Z f → ∃ S, Groups H C Z f S

end VASS.Linear.Grouping
