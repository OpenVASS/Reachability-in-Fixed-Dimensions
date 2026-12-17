import Proofs.Upper.ScanTickets.Closed
import Proofs.Upper.Assembly.Rows

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

variable {M c n L : ℕ} {A : Slice d} {k : Segment d} {g : Row d}
  {s : List (Slice d)} {t : List (Segment d)} {b : Row d}

namespace Slice

abbrev Stops (A : Slice d) := ↥A.part.stops.toFinset

structure Booking (d : ℕ) where
  n : ℕ
  L : ℕ
  pool : Pool d n
  price : Row d
  old : Fin n → ℝ

abbrev Bookings (A : Slice d) := A.Stops → Booking d

structure Valid (A : Slice d) (B : A.Bookings) (G : List (Arc d)) (H M S Q T : ℕ) : Prop where
  sub : ∀ j : A.Stops, (A.site j).graph ⊆ G
  pc : ∀ j : A.Stops, (A.site j).pc = A.part.project j.val.pc
  waiting : ∀ j : A.Stops, (A.site j).test = A.part.waiting
  bits : ∀ j, (B j).L ≤ M
  ticket : ∀ j : A.Stops, Ticket (A.site j) (B j).pool (B j).price (B j).L S T Q
  check : ∀ (j : A.Stops) a b, A.part.script = a ++ .stop j.val :: b → ∀ i ∈ A.part.waiting,
    ¬Reaches A.part.old (bare a) i H → i ∈ (A.site j).guard ∧ (B j).price i ≤ j.val.bill i
  positive : ∀ j i, 0 ≤ (B j).old i
  plan : ∀ j, ∑ i, (B j).old i • liftRow ((B j).pool.column i) = (A.site j).move

theorem select (h : A.Ready G J c H M W S Q T D) : ∃ B, A.Valid B G H M S Q T := by
  have hx (j : A.Stops) := h.sites j (List.mem_toFinset.mp j.property)
  have ht (j : A.Stops) := (hx j).2.2.2
  choose n L pool x hl hp hh using ht
  choose y hy hb using fun j => (hp j).old
  exact ⟨fun j => ⟨n j,L j,pool j,x j,y j⟩,fun j => (hx j).1,fun j => (hx j).2.1,
    fun j => (hx j).2.2.1,hl,hp,hh,hy,hb⟩

abbrev Vars (B : A.Bookings) := (j : A.Stops) × Fin (B j).n

def loc (B : A.Bookings) (j : A.Stops) (i : Fin (B j).n) : Vars B := ⟨j,i⟩

theorem inj (B : A.Bookings) (j : A.Stops) : Function.Injective (loc B j) := by
  intro x y e
  simpa [loc] using e

def entry (B : A.Bookings) (D : ℕ) (j : A.Stops) (i : Fin d) (a : Fin (B j).n) :=
  (D : ℤ) * (B j).pool.column a i

def mat (B : A.Bookings) (D : ℕ) (j : Check d) (i : Fin d) : Vars B → ℤ :=
  if h : j ∈ A.part.stops.toFinset then
    Assembly.gather (loc B ⟨j,h⟩) (entry B D ⟨j,h⟩ i)
  else 0

def wage (B : A.Bookings) (D : ℕ) (j : Vars B) := (B j.1).old j.2 / D

def segment (B : A.Bookings) (D : ℕ) (g : Row d) : Segment d where
  part := A.part
  dir := g
  Y := Vars B
  fin := inferInstance
  step := mat B D
  old := wage B D

theorem row_eq (B : A.Bookings) (D : ℕ) (j : A.Stops) (i : Fin d) :
    mat B D j i = Assembly.gather (loc B j) (entry B D j i) := dif_pos j.property

end Slice
end
end VASS.Ordinary.Raw.Terminal
