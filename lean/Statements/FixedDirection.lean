import Statements.Scripts

/-! Fixed-direction ordered access in the original graph, with
prescribed stops, first-hit comparisons and actions selected after
the travel. All norms use every displacement coordinate. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def Prior (x : Row d) (s : List (Event d)) (i : Fin d) (H : ℕ) :=
  ∀ a e b, s = a ++ e::b → x i + effect (bare a) i < H

structure Reference (G : List (Arc d)) (p q : ℕ) (S I : Finset (Fin d))
    (x b : Row d) (s : List (Event d)) (H : ℕ) : Prop where
  route : Script G p s q
  old : Relaxed G p q S I x b (bare s) H
  checks : ∀ u j v, s = u ++ .stop j::v → ∀ i ∈ S,
    ¬Reaches x (bare u) i H → j.bill i ≤ x i + effect (bare u) i

structure Admits (S : Finset (Fin d)) (x : Row d) (s : List (Event d)) (H Q : ℕ)
    (f : Check d → List (Arc d)) : Prop where
  early : ∀ u j v, s = u ++ .stop j::v → ∀ i ∈ S, ¬Reaches x (bare u) i H →
    effect (f j) i = 0 ∧ Legal {i} j.bill (f j)
  late : ∀ u v, s = u ++ v → ∀ i ∈ S, Prior x u i H → (H : ℤ) ≤ x i + effect (bare u) i →
    Protected {i} Q ((marks v).flatMap f)

def ChecksPaid (S : Finset (Fin d)) (x : Row d) (s : List (Event d))
    (f : Check d → List (Arc d)) :=
  ∀ u j v, s = u ++ .stop j::v → ∀ i ∈ S, j.bill i ≤ x i + effect (executeAt f u) i

/-- The same vector is used for the whole range. Travel for R is
fixed before any permitted closed actions are supplied. -/
def FixedDirection : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (p q l z N X T Q H : ℕ)
    (S I : Finset (Fin d)) (x b : Row d) (s : List (Event d)),
    let W := elementary c (d+l+z)
    2 ≤ N → G.length ≤ N → BoundUpdates G N → Native G l z →
    (marks s).length ≤ N → (∀ j ∈ marks s, ∀ i, j.amount i ≤ N) → T+Q ≤ 2^N →
    Peak N X W ≤ H → (∀ i ∈ S, x i ≤ X) → (∀ i ∈ S, b i ≤ N) →
    Reference G p q S I x b s H →
    ∃ g, Direction G S I g W ∧ ∀ R ≤ T, ∃ t,
      Script G p t q ∧ marks t = marks s ∧
      Meter g (bare t) R W (W*Q+N^W) ∧
      ∀ f, Admits S x s H Q f →
        ChecksPaid S x t f ∧ Meets S I x b R (executeAt f t) ∧
        ((∀ j ∈ marks s, Walk G j.pc (f j) j.pc) → Walk G p (executeAt f t) q)

end VASS.Ordinary.Travel
