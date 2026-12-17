import Statements.ScanForm

/-! Fixed directions and simultaneous positions on one side of an
interval. Each position offers a real total and a finite pool of
integral columns at the common scale. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

def CoversClosed (G : List (Arc d)) (V : Submodule ℝ (Stock d)) :=
  ∀ p w, Walk G p w p → liftRow (effect w) ∈ V

structure Slice (d : ℕ) where
  part : Part d
  site : Check d → Site d

namespace Slice

variable (A : Slice d)

def beginAt := A.part.project A.part.start
def endAt := A.part.project A.part.finish
def remaining := A.part.waiting \ A.part.activate

def sumBefore (b : List (Check d)) := (b.map fun j => (A.site j).move).sum

def next (a : Stock d) (i : Fin d) : ℝ :=
  if i ∈ A.part.activate then 0 else a i + A.sumBefore A.part.stops i

def Design (J : Finset (Fin d)) (E : ℝ) : Stock d → List (Slice d) → Prop
  | _, [] => True
  | a, A::s =>
    (∀ i ∈ J \ A.part.waiting, ∀ b c, A.part.stops = b ++ c →
      -E ≤ a i + A.sumBefore b i) ∧ Design J E (A.next a) s

def total (s : List (Slice d)) := (s.map fun A => A.sumBefore A.part.stops).sum

def reference (s : List (Slice d)) (i : Fin d) :=
  (s.map fun A => effect (bare A.part.script) i).sum

def Assigned (G : List (Arc d)) (H M S Q T : ℕ) (j : Check d) :=
  (A.site j).graph ⊆ G ∧ (A.site j).pc = A.part.project j.pc ∧
  (A.site j).test = A.part.waiting ∧
    ∃ (n L : ℕ) (P : Pool d n) (x : Row d), L ≤ M ∧ Ticket (A.site j) P x L S T Q ∧
      ∀ a b, A.part.script = a ++ .stop j :: b → ∀ i ∈ A.part.waiting,
        ¬Reaches A.part.old (bare a) i H → i ∈ (A.site j).guard ∧ x i ≤ j.bill i

structure Ready (G : List (Arc d)) (J : Finset (Fin d)) (c H M W S Q T D : ℕ) : Prop where
  peak : ∃ l z X, elementary c (d+l+z) ≤ W ∧ A.part.Prepared G l z S X H ∧
    Part.ceiling S X W ≤ H
  records : ∀ t, Script A.part.graph A.part.start t A.part.finish → marks t = A.part.stops →
    ∀ i, (D : ℤ) ∣ effect (bare t) i - effect (bare A.part.script) i
  times : A.part.stops.length ≤ M
  sites : ∀ j ∈ A.part.stops, A.Assigned G H M S Q T j
  active : A.part.activate ⊆ A.part.waiting
  waiting : A.part.waiting ⊆ J

end Slice

inductive Route (G : List (Arc d)) (J : Finset (Fin d)) (c M W S Q T D : ℕ) :
    ℕ → ℕ → Finset (Fin d) → Row d → List (Slice d) → Prop
  | nil {p b} : Route G J c M W S Q T D p p ∅ b []
  | cons {A : Slice d} {s q b H} :
      A.Ready G J c H M W S Q T D →
      (∀ i ∈ A.part.waiting, A.part.old i ≤ b i) →
      Route G J c M W S Q T D A.endAt q A.remaining A.part.target s →
      Route G J c M W S Q T D A.beginAt q A.part.waiting b (A::s)

def ticketSize (M : ℕ) := (M+1)^2

def ScanTickets : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (J U : Finset (Fin d)) (V : Submodule ℝ (Stock d))
    (M P R W C S Q T D p q : ℕ) (b : Row d) (s : List (Slice d)),
    Scale P R W S Q T → CoversClosed G V → Supported J V → d ≤ M → 0 < D → D ≤ 2^M →
    W ≤ C → C ≤ 2^(ticketSize M) → s.length ≤ M → ticketSize M ≤ S →
    Route G J c M W S Q T D p q U b s →
    ∃ (t : List (Segment d)) (B : SideData d),
      Compiled G J U V (ticketSize M) W C S Q T D p q b t B ∧
      Segment.reference t = Slice.reference s ∧ Segment.total t = Slice.total s ∧
      ∀ a E, Slice.Design J E a s → Segment.Design J E a t

end
end VASS.Ordinary.Raw.Terminal
