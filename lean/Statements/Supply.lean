import Statements.ZeroGain

/-! TQ A.3 for one expanded component. The split of the guarded
sites and the gain list are independent of the old run. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def Linked (G : List (Arc d)) (p : ℕ) :=
  ∀ a ∈ G, SameComponent G p a.src

def stages (d L V X : ℕ) : ℕ → ℕ
  | 0 => X
  | k+1 =>
    let B := stages d L V X k
    let M := priceSize d L V
    B + d*(M*X) + storedSize d L B * (d*(M*V))

def height (d L V X : ℕ) := stages d L V X d

def ComponentSupply : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p L V l v : ℕ) (S : Finset (Fin d)),
    Linked G p → G.length ≤ L → BoundUpdates G V → Native G l v →
    ∃ U ⊆ S, ∃ cs, Supply G p (S \ U) U cs ∧ cs.flatten.length + cs.length ≤ nativeSize d l v ∧
      ∀ (X r q : ℕ) w x, Walk G r w q → Legal S x w → (∀ i ∈ S, x i ≤ X) →
        Below (S \ U) x w (height d L V X)

end VASS.Ordinary.Travel
