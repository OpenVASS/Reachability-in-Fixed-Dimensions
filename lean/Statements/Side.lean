import Statements.PeakTickets

/-! The ordered stock tests of TQ (4.1) on an entire oriented side.
A stage ends with activation of zero or more waiting sites. Stock
tests apply at every boundary of the simultaneous movements. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d : ℕ}

structure Stage (d : ℕ) where
  part : Part d
  dir : Row d
  request : ℕ
  moves : Check d → Row d

namespace Stage

variable (k : Stage d)

def start := k.part.project k.part.start
def finish := k.part.project k.part.finish
def remaining := k.part.waiting \ k.part.activate
def advance := k.part.gain k.dir k.request k.moves
def reference := effect (bare k.part.script)

/-- The nominal reading at a newly activated site starts at its
own request. Deduct the current travel charge on available sites.
The tests deduct all remaining charges, so each reserve after
activation enters exactly once in every subsequent test. -/
def next (C : ℕ) (a : Row d) (i : Fin d) : ℤ :=
  if i ∈ k.part.activate then k.request else a i + movement k.moves k.part.stops i - ↑(C*k.request)

def bill (s : List (Stage d)) := (s.map Stage.request).sum

def Tests (J : Finset (Fin d)) (C : ℕ) (a : Row d) (s : List (Stage d)) :=
  ∀ i ∈ J \ k.part.waiting, ∀ b c, k.part.stops = b ++ c →
    (1 : ℤ) + (↑(C*bill (k::s)) : ℤ) ≤ a i + movement k.moves b i

def Selected (G : List (Arc d)) (H S Q T W : ℕ) :=
  Direction k.part.graph k.part.waiting k.part.activate k.dir W ∧
    ∀ r ≤ S, ∀ D m f, k.part.Actions G H S Q T D m f →
      ∃ w, k.part.Realized G S Q T D W r k.dir m w

def Records (D : ℕ) :=
  ∀ t, Script k.part.graph k.part.start t k.part.finish → marks t = k.part.stops →
    ∀ i, (D : ℤ) ∣ effect (bare t) i - k.reference i

def total (s : List (Stage d)) (i : Fin d) := (s.map fun k => k.advance i).sum

def original (s : List (Stage d)) (i : Fin d) := (s.map fun k => k.reference i).sum

end Stage

inductive Scanned {X : Type} (G : List (Arc d)) (J : Finset (Fin d)) (h : X → ℕ)
    (S Q T W C D : ℕ) : ℕ → ℕ → Finset (Fin d) → Row d → Row d → List (Stage d) → Prop
  | nil {p b a} : Scanned G J h S Q T W C D p p ∅ b a []
  | cons {k : Stage d} {s q b a H} :
      k.Selected G H S Q T W → k.request ≤ S → k.Records D →
      k.part.Ticketed G h H S Q T D k.moves →
      k.part.activate ⊆ k.part.waiting →
      (∀ i ∈ k.part.waiting, k.part.old i ≤ b i) →
      k.Tests J C a s →
      Scanned G J h S Q T W C D k.finish q k.remaining k.part.target (k.next C a) s →
      Scanned G J h S Q T W C D k.start q k.part.waiting b a (k::s)

def SideRule : Prop :=
  ∀ {d : ℕ} {X : Type} [Fintype X] (G : List (Arc d)) (J U : Finset (Fin d))
    (h : X → ℕ) (S P R Q T W C D p q : ℕ) (x u z : Stocking d) (s : List (Stage d)),
    Scale P R W S Q T → W ≤ C → D ≤ S → (∑ i, h i) ≤ S → s.length ≤ S →
    Scanned G J h S Q T W C D p q U (fun i => x i) (fun i => u i) s →
    (∀ i, ((x i : ℤ) - (T : ℤ)*u i).natAbs ≤ Q) →
    (∀ i, (z i : ℤ) = u i + Stage.total s i) →
    (∀ w, Walk G p w q → Legal (univ \ J) (fun i => x i) w) →
    ∃ w y, Run G ⟨p,x⟩ w ⟨q,y⟩ ∧ w.length ≤ T*S^143 ∧ Near T S Q y z ∧
      ∀ i, (D : ℤ) ∣ effect w i - Stage.original s i

end VASS.Ordinary.Raw.Terminal
