import Statements.PaySmall

/-! Combine supply and small payments on the two reserved sections.
The unchanged prefix can be arbitrarily long. A lower entrance x may
be used throughout the middle to cover a separate payment on the
omitted sites. The suffix needs the restored entrance only at its start. -/

namespace VASS.Linear.Ledger

open Ordered Selection

structure Middle {d : ℕ} {X I : Type} (f : X → I) (C : I → Stock d → Prop)
    (T : Finset (Fin d)) (ds es : List X) (x h : Stock d)
    (w a b p q r v t a' b' : List (Stock d)) : Prop where
  supply : Assigned f C ds a'
  payment : Assigned f C es b'
  paid : Paid T x (w++a'++b')
  total : (w++a'++b').sum = (w++a++b++p++q).sum + r.sum
  account : Preserves (w++a++b++p++q++v) (w++a'++b'++t)
  finish : ∀ y : Stock d, (∀ i ∈ T, x i ≤ y i) →
    (∀ i ∈ T, h i ≤ (y+(w++a++b++p++q).sum) i) →
    Paid T y (w++a'++b'++t)

def MiddlePayment : Prop :=
  ∀ {d : ℕ} {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
    (T R D : Finset (Fin d)) (cs ds es vs : List X) (x h z : Stock d)
    (w a b p q v r t : List (Stock d)),
    D ⊆ R → R ⊆ T → Greedy.Uses f S cs → Greedy.Full f S es →
    Assigned f C ds a → Assigned f C es b → Assigned f C cs p → Assigned f C es q →
    Paid R x (w++a++b) → (∀ u ∈ p, ∀ i ∈ D, u i ≤ 0) →
    (∀ k : ℕ, ∀ i ∈ D,
      0 ≤ (x+(w++a).sum) i + (b.take k).sum i + p.sum i + (q.take k).sum i) →
    Advance f C T z h vs ds v r t → (∀ i ∈ R, z i = 0) →
    (∀ i ∈ R \ D, expense (p++q) i ≤ r.sum i) →
    (∀ i ∈ T \ R, expense (w++a++b++p++q) i + z i ≤ x i) →
    ∃ a' b', Middle f C T ds es x h w a b p q r v t a' b'

end VASS.Linear.Ledger
