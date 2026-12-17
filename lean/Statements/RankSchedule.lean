import Statements.Budgets

/-! Local progress for the nested changes in the even-dimensional argument.
A request is a condition on a numerical bound. It can include the existence
of all the ports, words or descriptions required at that bound. -/

namespace VASS.Budget

open Ordinary

abbrev Requests := ℕ → (ℕ → Prop) → Prop

/-- Remaining outer changes, band steps and inner changes. A change in
a more significant digit may reset both less significant digits. -/
structure Counter where
  outer : ℕ
  band : ℕ
  inner : ℕ

def Counter.Fits (p : Counter) (n : ℕ) :=
  p.outer < n ∧ p.band < n ∧ p.inner < n

def Counter.Earlier (p q : Counter) :=
  p.outer < q.outer ∨
  p.outer = q.outer ∧ (p.band < q.band ∨ p.band = q.band ∧ p.inner < q.inner)

/-- A request for finitely many provisional alternatives. The numerical
ceiling must suffice for all of them, including those later discarded. -/
def Simultaneous (T : Requests) (x : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ (m : ℕ) (Q : Fin m → ℕ → Prop), (∀ i, T x (Q i)) ∧
    ∀ z, (∀ i, ∃ y ≤ z, Q i y) → P z

/-- Local descent, with no bound assumed on a history. The amount n is
fixed at entry. The request at a live state may depend on the current
data. Its continuation must handle every answer to that request. -/
def Schedule (T : Requests) (pay : ℕ → ℕ) (n x : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ live : Counter → ℕ → Prop,
    (P x ∨ ∃ p, p.Fits n ∧ live p x) ∧
    ∀ p a, p.Fits n → live p a →
      ∃ u ≤ pay a, ∃ Q, Simultaneous T u Q ∧
        ∀ v, Q v → ∃ y ≤ pay v, P y ∨
          ∃ q, q.Earlier p ∧ q.Fits n ∧ live q y

/-- The lower induction in HD §§3–4. At level two, F₃ is available
once on entry. Subsequent work at that level is elementary even after
a reset. Higher internal levels can use F₃ at each local step. -/
structure RecursiveStages (b : ℕ) (T : ℕ → Requests) : Prop where
  second : ∀ x P, T 2 x P →
    let A := block b x
    Schedule (T 1) (fun z => elementary b (A+z)) (elementary b A) A P
  later : ∀ j x P, T (j+3) x P →
    Schedule (T (j+2)) (block b) (block b x) x P

structure Stages (b : ℕ) (T : ℕ → Requests) : Prop extends RecursiveStages b T where
  first : ∀ x P, T 1 x P → ∃ y ≤ elementary b x, P y

def Outermost (b i s : ℕ) (T : ℕ → Requests) (P : ℕ → Prop) :=
  let N := elementary b s
  Schedule (T (i-2)) (if i = 3 then elementary b else block b) N N P

def ScheduleBound : Prop :=
  ∀ b, ∃ c, ∀ T, Stages b T → ∀ i s P, 3 ≤ i → Outermost b i s T P →
    ∃ y ≤ cutoff i c s, P y

end VASS.Budget
