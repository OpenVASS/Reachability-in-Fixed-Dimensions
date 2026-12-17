import Statements.ScanForm
import Proofs.Upper.Assembly.Rows

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

namespace Scan

variable {k : Segment d} {s : List (Segment d)} {b : Row d}

/-- A test involves at most one port, with coefficient one.
An activated site uses the reserve in place of that port. -/
structure Sheet (d : ℕ) where
  Y : Type
  U : Type
  finY : Fintype Y
  finU : Fintype U
  source : U → Option (Fin d)
  body : U → Y → ℤ
  bill : Y → ℤ
  move : Fin d → Y → ℤ
  old : Y → ℝ

attribute [instance] Sheet.finY Sheet.finU

variable (B : Sheet d)

def charge (a : Fin d → α) [Zero α] : Option (Fin d) → α
  | none => 0
  | some i => a i

def stockRow : Option (Fin d) → Fin d → ℤ
  | none => 0
  | some i => Assembly.unit i

def Sheet.valI (t : B.U) (a : Row d) (y : B.Y → ℕ) :=
  charge a (B.source t) + read (B.body t) y

def Sheet.valR (t : B.U) (a : Stock d) (y : B.Y → ℝ) :=
  charge a (B.source t) + evaluate (B.body t) y

def Sheet.data (M : Finset (Fin d)) : SideData d where
  Y := B.Y
  U := B.U
  finY := B.finY
  finU := B.finU
  mark := M
  add := B.move
  test t := Sum.elim (stockRow (B.source t)) (B.body t)
  old := B.old

def blank (d : ℕ) : Sheet d where
  Y := Empty
  U := Empty
  finY := inferInstance
  finU := inferInstance
  source := Empty.elim
  body := Empty.elim
  bill := Empty.elim
  move _ := Empty.elim
  old := Empty.elim

variable (k : Segment d) (C : ℕ)

abbrev Head (J : Finset (Fin d)) := ↥(J \ k.part.waiting) × Fin (k.part.stops.length+1)

def carry : Option (Fin d) → Option (Fin d)
  | none => none
  | some i => if i ∈ k.part.activate then none else some i

def transfer : Option (Fin d) → Option k.Y → ℤ
  | none => 0
  | some i =>
    if i ∈ k.part.activate then fun z => z.elim 1 0
    else fun z => z.elim (-(C : ℤ)) (k.stepSum k.part.stops i)

def push (J : Finset (Fin d)) : Sheet d where
  Y := (Option k.Y) ⊕ B.Y
  U := Head k J ⊕ B.U
  finY := inferInstance
  finU := inferInstance
  source := Sum.elim (fun t => some t.1.val) (carry k ∘ B.source)
  body := Sum.elim
    (fun t => Sum.elim
      (fun z => z.elim (-(C : ℤ)) (k.stepSum (k.part.stops.take t.2.val) t.1.val))
      (fun y => -(C : ℤ)*B.bill y))
    (fun t => Sum.elim (transfer k C (B.source t)) (B.body t))
  bill := Sum.elim (fun z => z.elim 1 0) B.bill
  move i := Sum.elim (fun z => z.elim (k.dir i) (k.stepSum k.part.stops i)) (B.move i)
  old := Sum.elim (fun z => z.elim 0 k.old) B.old

def form (C : ℕ) (J : Finset (Fin d)) : List (Segment d) → Sheet d
  | [] => blank d
  | k::s => push (form C J s) k C J

def pack {α : Type} (r : α) (m : k.Y → α) (y : B.Y → α) : (Option k.Y ⊕ B.Y) → α :=
  Sum.elim (fun z => z.elim r m) y

end Scan
end
end VASS.Ordinary.Raw.Terminal
