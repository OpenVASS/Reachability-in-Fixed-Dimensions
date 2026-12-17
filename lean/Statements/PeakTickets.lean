import Statements.PeakPart

/-! Applying a single homogeneous answer to all stops of a peak
part. The list of choices at a stop may use a proper subgraph. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d : ℕ} {X : Type}

def Part.Ticketed (B : Part d) (G : List (Arc d)) (h : X → ℕ) (H S Q T D : ℕ)
    (m : Check d → Row d) :=
  ∀ j ∈ B.stops, ∃ (Y : Site d) (n : ℕ) (P : Pool d n) (x : Row d) (M : ℕ) (e : Fin n → X),
    Y.graph ⊆ G ∧ Y.pc = B.project j.pc ∧ Y.test = B.waiting ∧
    Function.Injective e ∧ Ticket Y P x M S T Q ∧ m j = P.move (h ∘ e) D ∧
    ∀ a b, B.script = a ++ .stop j :: b → ∀ i ∈ B.waiting,
      ¬Reaches B.old (bare a) i H → i ∈ Y.guard ∧ x i ≤ j.bill i

def PeakTickets : Prop :=
  ∀ {d : ℕ} {X : Type} [Fintype X] (B : Part d) (G : List (Arc d)) (h : X → ℕ)
    (H S Q T D : ℕ) (m : Check d → Row d),
    (∑ i, h i) ≤ S → D ≤ S → B.Ticketed G h H S Q T D m →
    ∃ f, B.Actions G H S Q T D m f

end VASS.Ordinary.Raw.Terminal
