import Statements.StockLedger

/-! Advancing stock for the separated case of WA §6.2. The support
of the positive readings can be made simultaneous after one extra
complete section per tested stock. The separation at one is automatic
on integral assignments. -/

namespace VASS.Linear.Greedy

/-- Arbitrary consecutive complete sections, allowing repeated letters. -/
inductive Complete {X I : Type} (f : X → I) (S : Finset I) : ℕ → List X → Prop
  | nil : Complete f S 0 []
  | cons {t u n} : Full f S t → Complete f S n u → Complete f S (n+1) (t++u)

end VASS.Linear.Greedy

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

def scaled (α : ℝ) (p : List (Stock d)) := p.map (fun x => α • x)

/-- A plan on added sections ds followed by the old word cs.
The auxiliary entrance b is used only on the added sections. -/
structure Advance (f : X → I) (C : I → Stock d → Prop) (T : Finset (Fin d))
    (b x : Stock d) (cs ds : List X) (p r t : List (Stock d)) : Prop where
  early : Assigned f C ds r
  late : Assigned f C cs t
  supply : Paid T b r
  tail : Paid T (x+r.sum) t
  preserve : Preserves p (r++t)

def Separated (T : Finset (Fin d)) (p : List (Stock d)) :=
  ∀ u, u <+: p → ∀ i ∈ T, 0 < u.sum i → 1 ≤ u.sum i

def AdvanceSupport : Prop :=
  ∀ {d : ℕ} {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
    (T : Finset (Fin d)) (B : ℕ) (cs ds : List X) (p : List (Stock d)),
    Greedy.Uses f S cs → Greedy.Complete f S T.card ds → Assigned f C cs p →
    Paid T 0 p → Separated T p → (∀ i ∈ T, expense p i ≤ B) →
    ∃ r t, Advance f C T 0 0 cs ds p r t ∧
      ∀ u, u <+: p → ∀ i ∈ T, 0 < u.sum i → 1 ≤ ((B : ℝ)+2)^T.card * r.sum i

end VASS.Linear.Ledger
