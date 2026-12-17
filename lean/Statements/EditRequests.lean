import Statements.Blocks
import Statements.EditGrid

/-! WA E.1–E.3. Options may have an arbitrary index type. A request
is a nonempty list with repetition. Only the allowed dates, site and
observation counts and the entry bound affect its size. -/

namespace VASS.Linear.Edit

open Finset Matrix

structure Move (I J : Type) where
  time : ℕ
  stock : I → ℤ
  obs : J → ℤ

variable {I J U : Type}

def debit (f : U → Move I J) (w : List U) (t : ℕ) (i : I) :=
  (w.map fun u => if (f u).time < t then (f u).stock i else 0).sum

structure Request (h : ℕ) (T : ℕ → Finset I) (f : U → Move I J) (w : List U) : Prop where
  positive : w ≠ []
  final : ∀ i, (w.map fun u => (f u).stock i).sum = 0
  observed : ∀ j, (w.map fun u => (f u).obs j).sum = 0
  tested : ∀ t < h, ∀ i, i ∉ T t → debit f w (t+1) i ≤ 0

def rowCount (i j n : ℕ) := (i+j)+((i+j)+i*(n+1))

def requestBound (i j n M : ℕ) := chunkSize (rowCount i j n) (M+1)

variable [Fintype I] [Fintype J]

def Opposed (T : ℕ → Finset I) (f : U → Move I J) (h M : ℕ) :=
  ∃ (p : ℕ → I → ℝ) (z : J → ℝ), Monotone p ∧
    (∀ t < h, ∀ i ∈ T t, p t i = p (t+1) i) ∧
    ∀ u, p (f u).time ⬝ᵥ (fun i => ((f u).stock i : ℝ)) +
      z ⬝ᵥ (fun j => ((f u).obs j : ℝ)) ≤ -(M:ℝ)

def EditRequests : Prop :=
  ∀ {I J U : Type} [Fintype I] [Fintype J] (h n M : ℕ) (T : ℕ → Finset I)
    (f : U → Move I J) (s : Finset ℕ), s ⊆ range h → s.card ≤ n →
    (∀ u, (f u).time ∈ s) → (∀ u i, ((f u).stock i).natAbs ≤ M) →
    (∀ u j, ((f u).obs j).natAbs ≤ M) → 1 ≤ M →
    (∃ w, w.length ≤ requestBound (Fintype.card I) (Fintype.card J) n M ∧ Request h T f w) ∨
    Opposed T f h M

end VASS.Linear.Edit
