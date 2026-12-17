import Statements.ShortLoop

/-! A single bounded price controls both the geometry and the supply
of every simple cycle. The threshold for small relative cost can be
set after the supply, chart and loop bounds. -/

namespace VASS.Ordinary.Raw.Reward

open Chain

variable {d : ℕ}

def Supplied (J : Journey d) (π : Price d) (K : ℕ) :=
  ∃ (m : ℕ) (C : Fin m → List (Arc d)) (W : List (Arc d)),
    Catalogue J.graph C ∧ m ≤ K ∧ Rounding.single C ≤ K ∧
    Walk J.graph J.start.pc W J.finish.pc ∧ W.length ≤ K ∧
    ∀ q : ℕ, 0 < q → q*K < π.total J.start J.finish →
      ∃ n, Balance C W J.start J.finish n ∧ ∀ t, q ≤ n t

def SupplyRule : Prop :=
  ∃ a c, ∀ {d : ℕ} (J : Journey d) (L M F : ℕ),
    0 < L → d ≤ L → Served L J → Residual J (elementary c L) →
    elementary a L ≤ M → NearBoundary J M F →
    ∃ π : Price d, π.Proper J.graph ∧ π.Small M ∧
      F*π.total J.start J.finish ≤ distance J ∧ Supplied J π (elementary c L)

structure Sector (J : Journey d) (π : Price d) (i j k : Fin d) (σ : ℤ)
    (F K : ℕ) : Prop where
  proper : π.Proper J.graph
  small : π.Small K
  supply : Supplied J π K
  positive : 0 < π.total J.start J.finish
  near : F*π.total J.start J.finish ≤ distance J
  two : ExactlyTwo J F i j
  opposite : Opposite J.graph π i j K
  unit : σ.natAbs = 1
  motion : gain k σ J.word = (distance J : ℤ)
  unrelated : Unrelated J 1
  chart : ∃ C : Chart d, C.Valid J.graph π i k K ∧ C.direction j = 0 ∧
    ∀ l, F*(effect J.word l).natAbs ≤ distance J → C.direction l = 0

def Short (G : List (Arc d)) (i k : Fin d) (σ : ℤ) (K : ℕ) :=
  ∃ q w, Loop G i k σ q w ∧ w.length ≤ K

def Distant (G : List (Arc d)) (i k : Fin d) (σ : ℤ) (_ : ℕ) :=
  ¬Repeatable G i k σ ∧ SeparatedPair G i k σ

def BranchTest (P : ∀ {d}, List (Arc d) → Fin d → Fin d → ℤ → ℕ → Prop) (a e t : ℕ) :=
  ∃ b, ∀ {d : ℕ} (J : Journey d) (L : ℕ) (π : Price d) (i j k : Fin d) (σ : ℤ),
    0 < L → d ≤ L → Served L J → cycleRank J.graph = 3 → Separated J.graph →
    Residual J (elementary t L) → Sector J π i j k σ (elementary e L) (elementary a L) →
    P (unpaid π J.graph) i k σ (elementary a L) → HasPorts J (elementary b L)

def BranchImplication : Prop :=
  ∃ a e₀, ∀ e t, e₀ ≤ e →
    (BranchTest Short a e t ∧ BranchTest Distant a e t ↔ GapPorts 3)

end VASS.Ordinary.Raw.Reward
