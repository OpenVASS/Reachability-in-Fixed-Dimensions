import Statements.Capped

/-! Composition with a fixed intermediate walk, which may be empty.
Request enough on U to pay even the full cost of the suffix on these
sites. On the other sites a clipped target suffices. -/

namespace VASS.Ordinary.Travel

def request (K A B V R : ℕ) := (1+K)*R + (A+B+V)

def pasteCost (M A B V D : ℕ) := M*(A+B+V) + D + (V+A)

def Paste : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p q r s K M D A B V T : ℕ)
    (S I U J : Finset (Fin d)) (x y b f g : Row d) (w : List (Arc d)),
    U ⊆ S → J ⊆ S \ U → I ⊆ U ∪ J → (∀ i ∈ S, b i ≤ B) →
    Walk G r w s → Legal S y w → effort w ≤ V →
    Capped G p r S U x (clip y (A+V)) f (request K A B V T) M D →
    Capped G s q (S \ U) J (y + effect w) b g T K A →
    Capped G p q S I x b ((1+K) • f + g) T (M*(1+K)+K) (pasteCost M A B V D)

end VASS.Ordinary.Travel
