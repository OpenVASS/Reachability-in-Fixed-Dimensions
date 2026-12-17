import Statements.WideHigher

/-! A large change in a single stored reading at an old control whose
closed walks all have the same weak sign in that row. The order of
the two samples need not be their chronological order. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

def OneWay (G : List (Arc d)) (p : ℕ) (i : Fin d) :=
  (∀ w, Walk G p w p → 0 ≤ effect w i) ∨
    (∀ w, Walk G p w p → effect w i ≤ 0)

def Drift (A : Chunk d) (i : Fin d) (E : ℕ) :=
  ∃ p, OneWay A.word p i ∧ ∃ ξ η, Seen A.word A p ξ ∧ Seen A.word A p η ∧
    ξ i + E < η i

end VASS.Ordinary.Raw.Terminal.Outer
