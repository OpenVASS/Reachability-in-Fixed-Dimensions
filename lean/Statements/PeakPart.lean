import Statements.Spine
import Statements.FixedDirection

/-! A peak part of one scanned side. The script uses expanded
controls, e.g. with residues. Stops refer to the original controls
via 'project'. The same direction works for every reserve and all
subsequent choices of simultaneous actions. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d : ℕ}

def projectArc (p : ℕ → ℕ) (e : Arc d) : Arc d := ⟨p e.src,p e.dst,e.change⟩

structure Part (d : ℕ) where
  graph : List (Arc d)
  project : ℕ → ℕ
  start : ℕ
  finish : ℕ
  waiting : Finset (Fin d)
  activate : Finset (Fin d)
  old : Row d
  target : Row d
  script : List (Event d)

def movement (m : Check d → Row d) (a : List (Check d)) (i : Fin d) :=
  (a.map fun j => m j i).sum

def Lower (m : Check d → Row d) (a : List (Check d)) (i : Fin d) (u : ℤ) :=
  ∀ b c, a = b ++ c → u ≤ movement m b i

namespace Part

variable (B : Part d)

def stops := marks B.script

def gain (g : Row d) (r : ℕ) (m : Check d → Row d) (i : Fin d) :=
  (r : ℤ)*g i + movement m B.stops i

def ceiling (S X W : ℕ) := Peak (allowance S+1) X W

structure Prepared (G : List (Arc d)) (l z S X H : ℕ) : Prop where
  project : ∀ e ∈ B.graph, projectArc B.project e ∈ G
  native : Native B.graph l z
  count : B.graph.length ≤ allowance S
  updates : BoundUpdates B.graph (allowance S)
  times : B.stops.length ≤ S
  checks : ∀ j ∈ B.stops, ∀ i, j.amount i ≤ allowance S
  entry : ∀ i ∈ B.waiting, B.old i ≤ X
  exit : ∀ i ∈ B.waiting, B.target i ≤ allowance S
  ref : Reference B.graph B.start B.finish B.waiting B.activate B.old B.target B.script H

/-- Each action has a guard set of its own. After a hit on a waiting row
the terminal estimate permits a bounded loss on that row. Its planned
total is still zero. -/
structure Actions (G : List (Arc d)) (H S Q T D : ℕ)
    (m : Check d → Row d) (f : Check d → List (Arc d)) : Prop where
  zero : ∀ j ∈ B.stops, ∀ i ∈ B.waiting, m j i = 0
  play : ∀ j ∈ B.stops, ∃ U,
    Playback G U (B.project j.pc) j.bill (m j) T D Q Q (T*S^139) (f j) ∧
    ∀ a b, B.script = a ++ .stop j :: b → ∀ i ∈ B.waiting,
      ¬Reaches B.old (bare a) i H → i ∈ U

structure Realized (G : List (Arc d)) (S Q T D W r : ℕ) (g : Row d)
    (m : Check d → Row d) (w : List (Arc d)) : Prop where
  walk : Walk G (B.project B.start) w (B.project B.finish)
  meets : Meets B.waiting B.activate B.old B.target (T*r) w
  length : w.length ≤ T*S^142
  error : ∀ i, (effect w i - (T : ℤ)*B.gain g r m i).natAbs ≤ Q*S^4
  guard : ∀ u v, w = u ++ v → ∀ i b, Lower m B.stops i b →
    (T : ℤ)*b ≤ effect u i + (↑(W*(T*r)+Q*S^4) : ℤ)
  residue : ∃ t, Script B.graph B.start t B.finish ∧ marks t = B.stops ∧
    ∀ i, (D : ℤ) ∣ effect w i - effect (bare t) i

end Part

def PeakRule : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (B : Part d) (l z S X H P R W T Q : ℕ),
    Scale P R W S Q T → elementary c (d+l+z) ≤ W →
    B.Prepared G l z S X H → Part.ceiling S X W ≤ H →
    ∃ g, Direction B.graph B.waiting B.activate g W ∧
    ∀ r ≤ S, ∀ D m f, B.Actions G H S Q T D m f →
      ∃ w, B.Realized G S Q T D W r g m w

end VASS.Ordinary.Raw.Terminal
