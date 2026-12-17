import Statements.Equations
import Statements.ScanTickets

/-! Level equations across an interval. Port lower bounds and
residues are unary constraints. Only the annihilator readings
depend on both sides. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Finset

variable {d l r D L M S p q : ℕ} {G w : List (Arc d)}
  {J : Finset (Fin d)} {A : Spine d l r} {c : ℕ → Row d}
  {x y u v : Stocking d} {s t : List (Stage d)} {F : Fin d → Row d}

namespace Spine

def space (A : Spine d l r) := generated (fun a i => A.matrix i a)

def weighted (A : Spine d l r) (D : ℕ) (k : Fin l) (j : Fin r) (i : Fin d) :=
  (D : ℤ) * A.matrix i (k,j)

def levelCost (d M L : ℕ) := d * (minorSize d M * (L+L))

def SameLevel (F : Fin d → Row d) (x y u v : Stocking d) :=
  ∀ j, read (F j) u - read (F j) v = read (F j) x - read (F j) y

def Residue (D : ℕ) (x u : Stocking d) :=
  ∀ i, (D : ℤ) ∣ (u i : ℤ) - x i

def Recorded (A : Spine d l r) (D : ℕ) (x y : Stocking d) (a b : Row d) :=
  ∀ i, (D : ℤ) ∣ (y i : ℤ) - x i - (a i + (∑ k, effect (A.path k) i) - b i)

structure Levels (A : Spine d l r) (G : List (Arc d)) (J : Finset (Fin d))
    (F : Fin d → Row d) (c : ℕ → Row d) (D M L : ℕ) : Prop where
  defines : Defines F A.space
  small : Fits (minorSize d M) F
  support : Supported J A.space
  forward : CoversClosed G A.space
  backward : CoversClosed (back G) A.space
  columns : ∀ k j, liftRow (A.weighted D k j) ∈ A.space
  size : ∀ k, Fits (D*M) (A.weighted D k)
  agree : ∀ z, liftRow z ∈ A.space ↔ InSpace A.matrix z
  bounds : ∀ p q x y w, Run G ⟨p,x⟩ w ⟨q,y⟩ →
    ∀ j, (read (F j) x - read (F j) y).natAbs ≤ levelCost d M L
  exterior : ∀ p q x y w u v s t, Run G ⟨p,x⟩ w ⟨q,y⟩ → Floor J c p x →
    A.Recorded D x y (Stage.original s) (Stage.original t) →
    (∀ i ∉ J, min (x i) (L+L) ≤ u i) → Residue D x u → Residue D y v →
    SameLevel F x y u v → A.Exterior J c D p q u v s t

end Spine

def Annihilator : Prop :=
  ∀ {d l r : ℕ} (A : Spine d l r) (G : List (Arc d)) (J : Finset (Fin d))
    (c : ℕ → Row d) (D M L : ℕ),
    A.Valid G J M → A.Potential G c → (∀ p i, (c p i).natAbs ≤ L) →
    ∃ F, A.Levels G J F c D M L

end VASS.Ordinary.Raw.Terminal
