import Statements.ExtraSupply

/-! WA E.4–E.5. One lot per retained occurrence, all with unit mass.
Each stock coordinate is private to one original return. All original
and extra occurrences use the very same observations. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d : ℕ} {I J K U : Type}

def Band.size (E : Band) := E.low + E.block + 1

def weight (i j L : ℕ) := 1 + (i+j)*L

structure Table [Fintype I] (E : Band) (k h : ℕ) (D : K → Shorten.Slot d I) (A : I → U → ℤ)
    (W : Shorten.Inventory d K U) (V : K → ℕ)
    (Y : K → ℕ → Place d) (b : List (I → ℤ)) : Prop where
  sized : E.Sized d
  horizon : 0 < h
  ends : ∀ a, (W.word a).length < h*E.length
  chains : ∀ a, Chain E (D a) k (W.word a) (V a) (Y a)
  extra : Extras A W.extra E.edge (E.requests*E.copies) b

noncomputable def sites [Fintype K] (Y : K → ℕ → Place d) (t : ℕ) :
    Finset (K × Fin d) :=
  univ.filter fun ai => ai.2 ∈ (Y ai.1 t).free

noncomputable def makeLot (t : ℕ) (Q : Query d Empty)
    (f : J ⊕ I → Arc d → ℤ) : Lot d J I :=
  ⟨Q,f,⟨t,fun i => max 0 (-readings f Q.word (.inl i)),
    fun i => max 0 (readings f Q.word (.inl i)),
    fun j => readings f Q.word (.inr j),Q.word.length⟩⟩

noncomputable def Pattern.word (G : List (Arc d)) (S : Finset (Fin d)) (e : Pattern d) :=
  if h : ∃ w : List (Arc d), w ≠ [] ∧ (w : Multiset (Arc d)) = e.letters ∧
    Return G S S (Raw.Terminal.marking e.base) e.base.pc w
  then Classical.choose h else []

noncomputable def nativeMap (D : Shorten.Slot d I) (X : Place d) (a : K) :
    (K × Fin d) ⊕ I → Arc d → ℤ
  | .inl (a',i) => if a' = a ∧ i ∈ X.free then fun e => e.change i else fun _ => 0
  | .inr j => D.row j

noncomputable def native (D : Shorten.Slot d I) (X : Place d) (a : K)
    (t : ℕ) (e : Pattern d) : Lot d (K × Fin d) I :=
  let S := D.guard \ X.free
  makeLot t ⟨D.graph,S,e.base,e.word D.graph S,Empty.elim⟩ (nativeMap D X a)

def unitArc (d : ℕ) : Arc d := ⟨0,0,0⟩

noncomputable def columnLot (K : Type) (d : ℕ) (c : I → ℤ) : Lot d (K × Fin d) I :=
  makeLot 0 ⟨[unitArc d],∅,⟨0,0⟩,[unitArc d],Empty.elim⟩
    (Sum.elim (fun _ _ => 0) fun j _ => c j)

noncomputable def Place.items (X : Place d) := X.pool.toList

abbrev Index (h : ℕ) (Y : K → ℕ → Place d) (b : List (I → ℤ)) :=
  ((a : K) × (t : Fin h) × Fin (Y a t).items.length) ⊕ Fin b.length

noncomputable def lots (h : ℕ) (D : K → Shorten.Slot d I)
    (Y : K → ℕ → Place d) (b : List (I → ℤ)) : Index h Y b → Lot d (K × Fin d) I
  | .inl ⟨a,t,u⟩ => native (D a) (Y a t) a t ((Y a t).items.get u)
  | .inr u => columnLot K d (b.get u)

def PositionLots : Prop :=
  ∀ {d : ℕ} {I K U : Type} [Fintype I] [Fintype K] (E : Band) (k h : ℕ)
    (D : K → Shorten.Slot d I) (A : I → U → ℤ) (W : Shorten.Inventory d K U)
    (V : K → ℕ) (Y : K → ℕ → Place d) (b : List (I → ℤ)), Table E k h D A W V Y b →
    ∀ u, (lots h D Y b u).Valid h k E.edge E.size (sites Y) ∧
      (lots h D Y b u).item.Limited (weight (Fintype.card (K × Fin d)) (Fintype.card I) E.edge)

end VASS.Ordinary.Travel.Pricing.Tiles
