import Statements.Layers

/-! Ordered stops in the original graph. A stop has no effect on
travel and occurs at the specified control. Each action is tied to
its check, and the name allows distinct choices at repeated stops. -/

namespace VASS.Ordinary.Travel

inductive Event (d : ℕ) where
  | edge (a : Arc d)
  | stop (c : Check d)
  deriving DecidableEq

variable {d : ℕ}

inductive Script (G : List (Arc d)) : ℕ → List (Event d) → ℕ → Prop
  | nil (p) : Script G p [] p
  | edge {a w q} : a ∈ G → Script G a.dst w q → Script G a.src (.edge a::w) q
  | stop {j : Check d} {w q} : Script G j.pc w q → Script G j.pc (.stop j::w) q

def marks (w : List (Event d)) :=
  w.filterMap fun e => match e with
    | .edge _ => none
    | .stop c => some c

def executeAt (f : Check d → List (Arc d)) (w : List (Event d)) :=
  w.flatMap fun e => match e with
    | .edge a => [a]
    | .stop c => f c

def bare (w : List (Event d)) := executeAt (fun _ => []) w

namespace Layer

def encode (k : ℕ) : List (Event d) → List (Arc d)
  | [] => []
  | .edge a::s => copy k a :: encode k s
  | .stop c::s => debit k c :: refund k c :: encode (k+1) s

def checklist (w : List (Event d)) (k : ℕ) :=
  (marks w)[k]?.getD ⟨0,0,fun _ => 0⟩

def CheckRoutes : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p q : ℕ) (s : List (Event d)),
    Script G p s q →
    let m := (marks s).length
    let P := graph G m (checklist s)
    Walk P (port 0 p) (encode 0 s) (port m q) ∧
      ∀ v, Walk P (port 0 p) v (port m q) →
        ∃ t, Script G p t q ∧ marks t = marks s ∧ encode 0 t = v ∧
          effect (bare t) = effect v ∧ effort (bare t) ≤ effort v

end Layer
end VASS.Ordinary.Travel
