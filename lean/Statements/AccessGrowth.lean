import Statements.NativeGrowth

/-! The uniform version of TQ A.4. Native data enter W. Only the
old peak bound uses the actual size X of the initial marking. -/

namespace VASS.Ordinary.Travel

def Peak (N X W : ℕ) := (N+X)^(2^(N^W))

def Limits.Bounded (P : Limits) (W : ℕ) :=
  P.factor ≤ W ∧ ∀ N, 2 ≤ N →
    P.extra N ≤ N^W ∧ ∀ X, P.peak N X ≤ Peak N X W

def AccessGrowth : Prop :=
  ∃ c, ∀ d l z, (Limits.levels d l z d).Bounded (elementary c (d+l+z))

def UniformEntrance : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (p q l z N X T : ℕ) (S I : Finset (Fin d))
    (x b : Row d) (w : List (Arc d)),
    let W := elementary c (d+l+z)
    2 ≤ N → G.length ≤ N → BoundUpdates G N → Native G l z → T ≤ 2^N →
    (∀ i ∈ S, x i ≤ X) → (∀ i ∈ S, b i ≤ N) →
    Comparison G p q S I x b w (Peak N X W) →
    ∃ g, Capped G p q S I x b g T W (N^W)

end VASS.Ordinary.Travel
