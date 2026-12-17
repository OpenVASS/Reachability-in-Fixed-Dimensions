import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Relation

/-!
Exact reachability with signed unit updates. States are finite addresses,
and only the finitely many endpoints of listed edges and the two designated
states are used. A counter vector is nonnegative at *every* vertex.
-/

namespace VASS

inductive State
  | entry
  | exit
  | wire (i : ℕ)
  | left (v : State)
  | right (v : State)
  deriving DecidableEq

inductive UnitOp (ι : Type)
  | inc (i : ι)
  | dec (i : ι)
  deriving DecidableEq

abbrev Vec (ι : Type) := ι → ℕ

variable {ι : Type}

def UnitOp.Fires (a : UnitOp ι) (x y : Vec ι) : Prop :=
  match a with
  | .inc i => y i = x i + 1 ∧ ∀ j, j ≠ i → y j = x j
  | .dec i => x i = y i + 1 ∧ ∀ j, j ≠ i → y j = x j

structure Edge (ι : Type) where
  src : State
  op : UnitOp ι
  dst : State
  deriving DecidableEq

abbrev Graph (ι : Type) := List (Edge ι)

def Step (G : Graph ι) (x y : State × Vec ι) : Prop :=
  ∃ a, Edge.mk x.1 a y.1 ∈ G ∧ a.Fires x.2 y.2

def ReachesZero {d : ℕ} (G : Graph (Fin d)) : Prop :=
  Relation.ReflTransGen (Step G) (.entry, fun _ => 0) (.exit, fun _ => 0)

end VASS
