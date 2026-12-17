import Statements.AssemblyAnswer
import Statements.IntervalRun

/-! Compiling the peak parts of a scan into a single side of the
linear system. Movements at one position are simultaneous. A new
reserve is charged only on counters already available at that part.
The designation uses zero reserves. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

structure Segment (d : ℕ) where
  part : Part d
  dir : Row d
  Y : Type
  fin : Fintype Y
  step : Check d → Fin d → Y → ℤ
  old : Y → ℝ

attribute [instance] Segment.fin

namespace Segment

variable (k : Segment d)

def atCount (m : k.Y → ℕ) (r : ℕ) : Stage d :=
  ⟨k.part,k.dir,r,fun j i => read (k.step j i) m⟩

def ref := k.atCount 0 0

def stepSum (b : List (Check d)) (i : Fin d) : k.Y → ℤ := (b.map fun j => k.step j i).sum

def total (s : List (Segment d)) := (s.map fun A =>
  Visits.project (A.stepSum A.part.stops) A.old).sum

def reference (s : List (Segment d)) := Stage.original (s.map Segment.ref)

def next (a : Stock d) (i : Fin d) : ℝ :=
  if i ∈ k.part.activate then 0 else a i + evaluate (k.stepSum k.part.stops i) k.old

def Design (J : Finset (Fin d)) (E : ℝ) : Stock d → List (Segment d) → Prop
  | _, [] => True
  | a, k::s =>
    (∀ i ∈ J \ k.part.waiting, ∀ b c, k.part.stops = b ++ c →
      -E ≤ a i + evaluate (k.stepSum b i) k.old) ∧ Design J E (k.next a) s

structure Valid (G : List (Arc d)) (J : Finset (Fin d)) (V : Submodule ℝ (Stock d))
    (H K W S Q T D : ℕ) : Prop where
  select : k.ref.Selected G H S Q T W
  records : k.ref.Records D
  tickets : ∀ m : k.Y → ℕ, k.part.Ticketed G m H S Q T D (k.atCount m 0).moves
  active : k.part.activate ⊆ k.part.waiting
  waiting : k.part.waiting ⊆ J
  span : liftRow k.dir ∈ V
  shifts : ∀ y, Visits.project (k.stepSum k.part.stops) y ∈ V
  times : k.part.stops.length ≤ K
  vars : Fintype.card k.Y ≤ K
  coeff : ∀ j ∈ k.part.stops, Fits (2^K) (k.step j)
  old : ∀ j, 0 ≤ k.old j

end Segment

inductive Scan (G : List (Arc d)) (J : Finset (Fin d)) (V : Submodule ℝ (Stock d))
    (K W S Q T D : ℕ) : ℕ → ℕ → Finset (Fin d) → Row d → List (Segment d) → Prop
  | nil {p b} : Scan G J V K W S Q T D p p ∅ b []
  | cons {k : Segment d} {s q b H} :
      k.Valid G J V H K W S Q T D →
      (∀ i ∈ k.part.waiting, k.part.old i ≤ b i) →
      Scan G J V K W S Q T D k.ref.finish q k.ref.remaining k.part.target s →
      Scan G J V K W S Q T D k.ref.start q k.part.waiting b (k::s)

def scanSize (K : ℕ) := (K+1)^3

structure Compiled (G : List (Arc d)) (J U : Finset (Fin d)) (V : Submodule ℝ (Stock d))
    (K W C S Q T D p q : ℕ) (b : Row d) (s : List (Segment d)) (B : SideData d) : Prop where
  mark : B.mark = J \ U
  span : ∀ y, B.shift y ∈ V
  init : B.Initialize J
  old : ∀ j, 0 ≤ B.old j
  shift : B.shift B.old = Segment.total s
  tests : ∀ a E, Segment.Design J E a s → ∀ j, -E ≤ evaluate (B.test j) (Sum.elim a B.old)
  vars : Fintype.card B.Y ≤ scanSize K
  rows : Fintype.card B.U ≤ scanSize K
  adds : Fits (2^(scanSize K)) B.add
  fits : Fits (2^(scanSize K)) B.test
  realizes : ∀ {X : Type} [Fintype X] (h : X → ℕ) (e : B.Y → X) (x a z : Stocking d),
    (∑ i, h i) ≤ S → Function.Injective e → (∀ i ∈ U, b i ≤ (x i : ℤ)) →
    (∀ i, ((x i : ℤ) - (T : ℤ)*a i).natAbs ≤ Q) →
    B.Solution a (h ∘ e) z → ∃ t, Oriented G J h S Q T W C D p q x z t ∧
      Stage.original t = Segment.reference s

def ScanForm : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (J U : Finset (Fin d)) (V : Submodule ℝ (Stock d))
    (K W C S Q T D p q : ℕ) (b : Row d) (s : List (Segment d)),
    Supported J V → d ≤ K → W ≤ C → C ≤ 2^K → s.length ≤ K → K ≤ S →
    Scan G J V K W S Q T D p q U b s →
    ∃ B, Compiled G J U V K W C S Q T D p q b s B

end
end VASS.Ordinary.Raw.Terminal
