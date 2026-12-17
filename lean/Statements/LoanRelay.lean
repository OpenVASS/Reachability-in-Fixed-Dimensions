import Statements.PartialAdvance

/-! A single deferred movement crosses a supply section and an
intermediate word. One matching position receives the movement together
with its old assignment. Every original test is imposed on the new word. -/

namespace VASS.Linear.Ledger

open Ordered Selection

def LoanRelay : Prop :=
  ∀ {d : ℕ} {X I : Type} (f : X → I) (C : I → Stock d → Prop) (T : Finset (Fin d))
    (cs ds : List X) (a : X) (x b y z : Stock d)
    (p q w m v r t : List (Stock d)),
    Preserves p (q++[z]) → Paid T x q →
    Assigned f C ds w → Conic (C (f a)) y → Conic (C (f a)) z →
    Advance f C T b (x+(p++w++m++[y]).sum) cs ds v r t →
    (∀ u, u <+: w → ∀ i ∈ T, z i + b i ≤ (x+p.sum) i + u.sum i) →
    (∀ u, u <+: m → ∀ i ∈ T, z i - r.sum i ≤ (x+(p++w).sum) i + u.sum i) →
    ∃ w', Together w r w' ∧ Assigned f C ds w' ∧ Conic (C (f a)) (y+z) ∧
      Paid T x (q++w'++m++[y+z]++t) ∧
      Preserves (p++w++m++[y]++v) (q++w'++m++[y+z]++t)

end VASS.Linear.Ledger
