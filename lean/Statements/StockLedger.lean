import Statements.CompleteSections

/-! Stock and variation accounting for WA §§6.1–6.4. The stock
tests can be imposed on a subset of coordinates. The totals and
variation bounds refer to the entire physical vector. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}

def expense (p : List (Stock d)) : Stock d := (p.map variation).sum

def Paid (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) :=
  ∀ u, u <+: p → ∀ i ∈ T, 0 ≤ x i + u.sum i

def Preserves (p q : List (Stock d)) :=
  q.sum = p.sum ∧ expense q ≤ expense p

/-- Initial stock covers every debit, in any order. -/
def FreeOrder (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) :=
  ∀ i ∈ T, expense p i - p.sum i ≤ 2*x i

def Assigned (f : X → I) (C : I → Stock d → Prop) :=
  List.Forall₂ (fun a v => Conic (C (f a)) v)

inductive Together : List (Stock d) → List (Stock d) → List (Stock d) → Prop
  | nil : Together [] [] []
  | cons {p q r : List (Stock d)} {x y} : Together p q r → Together (x::p) (y::q) ((x+y)::r)

/-- The first list consists of outstanding payments. The second is
the plan on the payment section. The extra stock b is only needed
to cover the positive parts on the pending list. -/
def StockLedger : Prop :=
  ∀ {d : ℕ} {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
    (cs ds : List X) (p q : List (Stock d)),
    Greedy.Uses f S cs → Greedy.Full f S ds → Assigned f C cs p → Assigned f C ds q →
    ∃ r t, Assigned f C ds r ∧ Together r q t ∧ Assigned f C ds t ∧
      Preserves p r ∧ Preserves (p++q) t ∧
      ∀ (T : Finset (Fin d)) (x b : Stock d), Paid T x q →
        (∀ i ∈ T, expense p i + p.sum i ≤ 2*b i) → Paid T (x+b-p.sum) t

end VASS.Linear.Ledger
