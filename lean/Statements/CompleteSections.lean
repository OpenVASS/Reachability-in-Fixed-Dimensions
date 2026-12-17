import Statements.Conic

/-! Complete sections for WA §6. Work from the right so the remainder
after the first visit of a shortest complete suffix omits a letter. -/

namespace VASS.Linear.Greedy

variable {X I : Type} {f : X → I} {S S' : Finset I} {w u v t z : List X}
    {x y : X} {a b n k l : ℕ}

def Uses (f : X → I) (S : Finset I) (w : List X) :=
  ∀ x ∈ w, f x ∈ S

def Full (f : X → I) (S : Finset I) (w : List X) :=
  ∀ i ∈ S, ∃ x ∈ w, f x = i

def Smaller (f : X → I) (S : Finset I) (w : List X) :=
  ∃ S' : Finset I, S' ⊂ S ∧ Uses f S' w

/-- Consecutive short complete suffixes, in their original order. -/
inductive Blocks (f : X → I) (S : Finset I) : ℕ → List X → Prop
  | nil : Blocks f S 0 []
  | cons {x t u n} : Full f S (x::t) → Smaller f S t →
      Blocks f S n u → Blocks f S (n+1) ((x::t)++u)

/-- At most n isolated letters, each preceded by an interval on
a smaller alphabet. The last interval is also on a smaller alphabet. -/
inductive Fragments (f : X → I) (S : Finset I) : ℕ → List X → Prop
  | last {t} : Smaller f S t → Fragments f S 0 t
  | cons {t x w n} : Smaller f S t → Fragments f S n w →
      Fragments f S (n+1) (t++x::w)

def CompleteSections : Prop :=
  ∀ {X I : Type} (f : X → I) (S : Finset I) (w : List X) (n : ℕ),
    S.Nonempty → Uses f S w →
    (∃ k ≤ n, Fragments f S k w) ∨
    ∃ u : List X, ∃ x v, w = u++x::v ∧ Blocks f S (n+1) (x::v) ∧ Fragments f S n v

/-- Choosing one occurrence of every letter in each of n consecutive
sections only requires a subsequence of length n times the alphabet. -/
def CompactSections : Prop :=
  ∀ {X I : Type} (f : X → I) (S : Finset I) (w : List X) (n : ℕ),
    Blocks f S n w → ∃ ws : List (List X), ws.length = n ∧ List.Sublist ws.flatten w ∧
      ∀ t ∈ ws, Full f S t ∧ (t.map f).Nodup ∧ t.length = S.card

end VASS.Linear.Greedy
