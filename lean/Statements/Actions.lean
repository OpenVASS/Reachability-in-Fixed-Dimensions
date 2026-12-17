import Statements.FirstHit

/-! Action insertion on a chain in which checks have already been
encoded by debit and refund edges. The tag selects the debit. For
control and length the travel still includes the two check edges.
The executed word inserts each action just before the debit. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def Forced (G : List (Arc d)) (tag : Arc d → Bool) :=
  ∀ p q u v, Walk G p u q → Walk G p v q → u.filter tag = v.filter tag

def Funded (f : Arc d → List (Arc d)) (i : Fin d) (a : Arc d) :=
  effect (f a) i = 0 ∧ Legal {i} (-a.change) (f a)

def insertions (tag : Arc d → Bool) (f : Arc d → List (Arc d)) (w : List (Arc d)) :=
  (w.filter tag).flatMap f

def perform (tag : Arc d → Bool) (f : Arc d → List (Arc d)) (w : List (Arc d)) :=
  w.flatMap fun a => if tag a then f a ++ [a] else [a]

/-- Deficits of pre-hit actions are bounded by their checks. From
the first hit onwards one common loss budget covers *every prefix*
of the concatenated actions on that coordinate. -/
structure Allowed (tag : Arc d → Bool) (f : Arc d → List (Arc d)) (S : Finset (Fin d))
    (x : Row d) (w : List (Arc d)) (H Q : ℕ) : Prop where
  early : ∀ u a v, w = u ++ a::v → tag a = true →
    ∀ i ∈ S, ¬Reaches x u i H → Funded f i a
  late : ∀ u v, w = u ++ v → ∀ i ∈ S, Before x u i H → (H : ℤ) ≤ x i + effect u i →
    Protected {i} Q (insertions tag f v)

def ActionAccess : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (tag : Arc d → Bool) (p q l z N X T Q H : ℕ)
    (S I : Finset (Fin d)) (x b : Row d) (w : List (Arc d)),
    let W := elementary c (d+l+z)
    2 ≤ N → G.length ≤ N → BoundUpdates G N → Native G l z → T+Q ≤ 2^N →
    Peak N X W ≤ H → (∀ i ∈ S, x i ≤ X) → (∀ i ∈ S, b i ≤ N) →
    Forced G tag → Relaxed G p q S I x b w H →
    ∃ g, Direction G S I g W ∧ ∀ R ≤ T, ∃ v,
      Walk G p v q ∧ v.filter tag = w.filter tag ∧
      Meter g v R W (W*Q+N^W) ∧
      ∀ f, Allowed tag f S x w H Q → Meets S I x b R (perform tag f v)

end VASS.Ordinary.Travel
