import Statements.RankTwoHeight

/-! Cutting one projected walk at the ends of strict covers.
Each chosen cover is a suffix of the portion just completed.
It can be repeated there for arbitrarily high later requests. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}

structure Portion (d : ℕ) where
  start : ℕ
  finish : ℕ
  old : Row d
  word : List (Arc d)
  guard : Finset (Fin d)
  keep : Finset (Fin d)
  pump : List (Arc d)

def Portion.exit (P : Portion d) := P.old + effect P.word

structure Portion.Valid (P : Portion d) (G : List (Arc d)) (B : ℕ) : Prop where
  walk : Walk G P.start P.word P.finish
  legal : Legal P.guard P.old P.word
  bound : Travel.Below P.guard P.old P.word B
  subset : P.keep ⊆ P.guard
  suffix : ∃ u, P.word = u ++ P.pump
  loop : Walk G P.finish P.pump P.finish
  safe : Legal P.guard P.exit P.pump
  flat : Restores P.keep P.pump
  gain : ∀ i ∈ P.guard \ P.keep, 0 < effect P.pump i

inductive Portions (G : List (Arc d)) (B : ℕ) :
    ℕ → ℕ → Row d → List (Arc d) → Finset (Fin d) → Finset (Fin d) →
    List (Portion d) → Prop where
  | nil (p x W) : Portions G B p p x [] W W []
  | cons {P ps q w U} : Portion.Valid P G B →
      Portions G B P.finish q P.exit w P.keep U ps →
      Portions G B P.start q P.old (P.word ++ w) P.guard U (P::ps)

def ReleaseCuts : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (p q : ℕ)
    (x : Row d) (w : List (Arc d)) (L V A : ℕ),
    G.length ≤ L → BoundUpdates G V → rankOn (cycleSpace G) W ≤ 2 →
    Walk G p w q → Legal W x w → (∀ i ∈ W, x i ≤ A) →
    let B := (1+A) * elementary c (d+L+V)
    ∃ U ps, Portions G B p q x w W U ps ∧ ps.length + U.card ≤ W.card + 1 ∧
      U ⊆ W ∧ Travel.Below U x w B

end VASS.Ordinary.Raw.Terminal
