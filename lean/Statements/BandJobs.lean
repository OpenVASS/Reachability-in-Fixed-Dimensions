import Statements.BandRequest

/-! WA E.5. A request specifies a finite list of jobs. A job either
uses a genuine substitution at a named position of one return or
erases a positive number of units with a given observation column. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

inductive Job (d : ℕ) (K I : Type) where
  | apply (slot : K) (time : ℕ) (action : Action d)
  | omit (column : I → ℤ) (count : ℕ)

variable {d : ℕ} {I K U : Type}

def Job.Valid (E : Band) (h : ℕ) (D : K → Shorten.Slot d I)
    (Y : K → ℕ → Place d) (b : List (I → ℤ)) : Job d K I → Prop
  | .apply a t z => t < h ∧ z.Valid (D a).graph ((D a).guard \ (Y a t).free) ∧
      z.pattern ∈ (Y a t).pool ∧ z.copiesUsed ≤ E.copies ∧
      1 ≤ z.erased.length ∧ z.erased.length ≤ E.copies * E.block ∧
      z.erased ⊆ (D a).graph ∧ Restores ((D a).guard \ (Y a t).free) z.erased
  | .omit c n => c ∈ b ∧ 1 ≤ n ∧ n ≤ E.copies

noncomputable def Job.move (D : K → Shorten.Slot d I)
    (Y : K → ℕ → Place d) : Job d K I → Move (K × Fin d) I
  | .apply a t z => ⟨t,fun ai =>
      if ai.1 = a ∧ ai.2 ∈ (Y a t).free then effect z.erased ai.2 else 0,
      fun j => reading ((D a).row j) z.erased⟩
  | .omit c n => ⟨0,0,fun j => n * c j⟩

structure Jobs [Fintype K] (E : Band) (h : ℕ) (D : K → Shorten.Slot d I)
    (Y : K → ℕ → Place d) (b : List (I → ℤ)) (v : List (Job d K I)) : Prop where
  length : v.length ≤ E.requests
  valid : ∀ z ∈ v, z.Valid E h D Y b
  request : Request h (sites Y) (Job.move D Y) v

def BandJobs : Prop :=
  ∀ {d : ℕ} {I K U : Type} [Fintype I] [Fintype K] (E : Band) (k h : ℕ)
    (D : K → Shorten.Slot d I) (A : I → U → ℤ) (W : Shorten.Inventory d K U)
    (V : K → ℕ) (Y : K → ℕ → Place d) (b : List (I → ℤ)), Table E k h D A W V Y b →
    Selected h (sites Y) (lots h D Y b) E.copies E.requests →
    ∃ v, Jobs E h D Y b v

end VASS.Ordinary.Travel.Pricing.Tiles
