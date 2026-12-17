import Statements.Paste

/-! Small starting values, TQ A.4 and fixed-direction access §3.
N bounds the expanded graph, updates, small targets and bit length
of the maximum request. The recursion is on the number of guards. -/

namespace VASS.Ordinary.Travel

structure Limits where
  factor : ℕ
  extra : ℕ → ℕ
  peak : ℕ → ℕ → ℕ

namespace Limits

def depth (d l z N : ℕ) := routeCost d N N l z (2^N) + N

def first (d l z N : ℕ) := shortSize d N N (depth d l z N)

def need (P : Limits) (N : ℕ) := request P.factor (P.extra N) N (1+N) (2^N)

def larger (P : Limits) (d l z N : ℕ) :=
  N * Store.width (first d l z N) + (P.extra N + (1+N)) + Nat.size (P.need N) + N

def middle (P : Limits) (d l z N X : ℕ) :=
  P.peak (P.larger d l z N) X + first d l z N + 1

def entrance (P : Limits) (d l z N X : ℕ) := P.middle d l z N X + N + X

def next (P : Limits) (d l z : ℕ) : Limits where
  factor := routeSlope d l z + (P.factor*(1+P.factor)+P.factor)
  extra N :=
    let Z := first d l z N
    let D := P.extra (P.larger d l z N) + Z
    Z*(1+N) + depth d l z N + D + pasteCost P.factor (P.extra N) N (1+N) D
  peak N X :=
    let Y := P.entrance d l z N X
    Y + P.peak N Y + routeHeight d N N Y (N+1) + 1

def levels (d l z : ℕ) : ℕ → Limits
  | 0 => ⟨0, fun N => N*(1+N), fun _ _ => 0⟩
  | n+1 => (levels d l z n).next d l z

def Handles (P : Limits) (d l z n : ℕ) :=
  ∀ (G : List (Arc d)) (p q N X : ℕ) (S I : Finset (Fin d)) (x b : Row d) (w : List (Arc d)),
    G.length ≤ N → BoundUpdates G N → Native G l z → S.card ≤ n →
    (∀ i ∈ S, x i ≤ X) → (∀ i ∈ S, b i ≤ N) →
    Comparison G p q S I x b w (P.peak N X) →
    ∃ g, Capped G p q S I x b g (2^N) P.factor (P.extra N)

end Limits

def SmallEntrance : Prop :=
  ∀ d l z, (Limits.levels d l z d).Handles d l z d

end VASS.Ordinary.Travel
