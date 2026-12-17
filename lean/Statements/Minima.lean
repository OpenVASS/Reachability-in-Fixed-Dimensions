import Statements.GuardMap

/-! Combining positively proportional guards on the whole cycle
space before doing facet comparisons. Only the common slack in
the equations tying the ports is allowed to grow with the stocks. -/

namespace VASS.Ordinary.Raw

open Chain

variable {d : ℕ}

def PositivePair (G : List (Arc d)) (i j : Fin d) :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ c, SimpleCycle G c →
    (a : ℤ)*effect c i = (b : ℤ)*effect c j

def Separated (G : List (Arc d)) :=
  ∀ i j, (∃ c, SimpleCycle G c ∧ effect c i ≠ 0) → PositivePair G i j → i = j

def GuardMap.Small (f : GuardMap d) (M : ℕ) :=
  (∀ i, f.weight i ≤ M) ∧ (∀ p i, f.offset p i ≤ M)

def Grouped (J K : Journey d) (M : ℕ) :=
  ∃ (f : GuardMap d) (s : Stocking d),
    f.Sound J.graph ∧ f.Small M ∧ K.graph = J.graph.map f.edge ∧
    K.word = J.word.map f.edge ∧ f.Ties s J.start K.start ∧ f.Ties s J.finish K.finish

def Minima : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ), d ≤ L → Ready L (.visit J) →
    let M := elementary c L
    ∃ K, Ready M (.visit K) ∧ K.graph.length = J.graph.length ∧
      cycleRank K.graph = cycleRank J.graph ∧ Separated K.graph ∧ Grouped J K M

end VASS.Ordinary.Raw
