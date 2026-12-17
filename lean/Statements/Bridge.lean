import Statements.Axes
import Statements.ResidualAccess

/-! Correct residues at common depth using short walks on the axes.
This connection lemma requires no bound on a run between the ends. -/

namespace VASS.Ordinary

variable {d : ℕ}

def Aligned (G : List (Arc d)) (D : ℕ) (x y : Config d) :=
  ∃ w, Walk G x.pc w y.pc ∧
    ∀ i, (x.stock i : ℤ) + effect w i ≡ y.stock i [ZMOD (D : ℤ)]

def Bridge : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (Q : Finset ℕ) (V D L B : ℕ) (x y : Config d),
    Depth.DataBound G Q V → 0 < D → Axis G x.pc D L → Aligned G D x y →
    let N := Q.card*D^d
    Depth.Deep (V*L) x → Depth.Deep (V*L+2*(V*N)) y →
    Linear.Bounded B x.stock → Linear.Bounded B y.stock →
    ∃ w, Run G x w y ∧ w.length ≤ d*(B+V*N)*L+N

/-- The control graph has no nonzero weak cycle price. The resulting
alternative has no witness-bound premise at any dimension. -/
def FlexibleSplit : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d), A.stronglyConnected → ¬ Priced A.graph →
    Reachable A →
    (∃ i n, Eliminate.BoundedRun A i (elementary c A.size) n) ∨
      Short A (elementary c A.size)

def oddFlexible (d : ℕ) (A : Instance d) := oddComponent d A ∧ ¬ Priced A.graph

end VASS.Ordinary
