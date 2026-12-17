import Statements.ReleaseCuts

/-! RP §3 inserts copies of each cover at its closing cut.
The period and peak request can be chosen after all the cuts.
A released counter may become negative on the comparison. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}
variable {P : Portion d} {ps : List (Portion d)}
variable {R : ℕ} {head tail : List (Portion d)}

def Portion.insert (D T : ℕ) (P : Portion d) := P.word ++ copies P.pump (D*T)

def inserted (D T : ℕ) (ps : List (Portion d)) := ps.flatMap (Portion.insert D T)

structure InsertedAccess (G : List (Arc d)) (W U : Finset (Fin d)) (p q : ℕ)
    (x : Row d) (w : List (Arc d)) (ps : List (Portion d)) (D T : ℕ) : Prop where
  compare : ∀ S ⊆ W, (∀ i ∈ S, Reaches x w i T) →
    Relaxed G p q W S x (x + effect w) (inserted D T ps) T
  residue : ∀ i, (D : ℤ) ∣ effect (inserted D T ps) i - effect w i
  hit : ∀ i ∈ W \ U, Reaches x (inserted D T ps) i T
  exact : ∀ i ∈ U, effect (inserted D T ps) i = effect w i
  atCut : ∀ head P tail, ps = head ++ P::tail →
    ∀ u v, P.word = u ++ v → ∀ i ∈ W,
    ¬Reaches x (inserted D T head ++ u) i T →
    i ∈ P.guard ∧ x i + effect (inserted D T head ++ u) i = P.old i + effect u i

def ReleaseAccess : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (W U : Finset (Fin d)) (p q : ℕ)
    (x : Row d) (w : List (Arc d)) (ps : List (Portion d)) (B D T : ℕ),
    0 < D → (∀ i ∈ W, 0 ≤ x i) → Portions G B p q x w W U ps →
    InsertedAccess G W U p q x w ps D T

end VASS.Ordinary.Raw.Terminal
