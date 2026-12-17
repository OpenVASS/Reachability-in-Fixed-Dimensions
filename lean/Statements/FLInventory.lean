import Statements.ReturnPrices
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-! FE Section 4.1 and FL Section 2. Attach one kind of control loop
to the base for each integral expenditure. A spare, unguarded
coordinate distinguishes the loops. Its value is never tested.
Every accepted substitute decodes to an accepted return whose
expenditures are bounded by the remaining loop counts. -/

namespace VASS.Ordinary.Travel.Pricing.Inventory

variable {d : ℕ} {J H : Type}

def liftArc (e : Arc d) : Arc (d+1) :=
  ⟨e.src, e.dst, Fin.cons 0 e.change⟩

def lower (e : Arc (d+1)) : Arc d :=
  ⟨e.src, e.dst, fun i => e.change i.succ⟩

def erase (w : List (Arc (d+1))) : List (Arc d) :=
  w.filterMap fun e => if e.change 0 = 0 then some (lower e) else none

def lift (f : Arc d → ℤ) (e : Arc (d+1)) : ℤ :=
  if e.change 0 = 0 then f (lower e) else 0

def liftBase (x : Config d) : Config (d+1) :=
  ⟨x.pc, Fin.cons 0 x.stock⟩

def liftGuard (S : Finset (Fin d)) : Finset (Fin (d+1)) :=
  S.image Fin.succ

variable [Fintype H]

noncomputable def tag (j : H) : ℤ := ((Fintype.equivFin H j).val : ℤ) + 1

noncomputable def loop (d p : ℕ) (j : H) : Arc (d+1) :=
  ⟨p, p, Fin.cons (tag j) (fun _ => 0)⟩

noncomputable def selector (j : H) (e : Arc (d+1)) : ℤ :=
  if e.change 0 = tag j then 1 else 0

noncomputable def loops (d p : ℕ) (c : H → ℕ) : List (Arc (d+1)) :=
  Finset.univ.toList.flatMap fun j => List.replicate (c j) (loop d p j)

noncomputable def encode (Q : Query d J) (E : H → Arc d → ℤ) : Query (d+1) (J ⊕ H) where
  graph := Q.graph.map liftArc ++ (Finset.univ : Finset H).toList.map (loop d Q.base.pc)
  guard := liftGuard Q.guard
  base := liftBase Q.base
  word := Q.word.map liftArc ++ loops d Q.base.pc (fun j => (reading (E j) Q.word).toNat)
  test := Sum.elim (fun i => lift (Q.test i))
    (fun j e => selector j e - lift (E j) e)

def InventoryEncoding : Prop :=
  ∀ {d L : ℕ} {J H : Type} [Fintype H] (Q : Query d J) (E : H → Arc d → ℤ),
    Q.Ready L → Limited Q.graph E L → (∀ j, 0 ≤ reading (E j) Q.word) →
    let B := encode Q E
    B.Ready (L + Fintype.card H + 1) ∧
    erase B.word = Q.word ∧
    (∀ j, reading (selector j) B.word = reading (E j) Q.word) ∧
    (∀ {I : Type} (A : I → Arc d → ℤ), Limited Q.graph A L →
      Limited B.graph (fun i => lift (A i)) L) ∧
    (∀ y, B.accepts y → Q.accepts (erase y) ∧
      ∀ j, reading (E j) (erase y) ≤ reading (selector j) y) ∧
    ∀ r y, B.substitute r y → Q.substitute r (erase y) ∧
      ∀ j, reading (E j) (erase y) ≤ r * reading (E j) Q.word

end VASS.Ordinary.Travel.Pricing.Inventory
