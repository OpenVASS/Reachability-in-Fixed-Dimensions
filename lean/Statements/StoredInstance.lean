import Statements.Store

/-! Exact replacement of an entire instance by a finite product
when a row has one weak sign on cycles. -/

namespace VASS.Ordinary.Store

variable {d : ℕ}

def liftInstance (A : Instance d) (f : Row d) (B : ℕ) : Instance d :=
  ⟨liftConfig f B A.source,liftConfig f B A.target,product A.graph f B⟩

def capacity (A : Instance d) (f : Row d) (M : ℕ) :=
  max (Linear.read f A.source.stock).natAbs (Linear.read f A.target.stock).natAbs +
    A.graph.length*M

def WholeProduct : Prop :=
  ∀ {d : ℕ} (A : Instance d) (f : Row d) (M : ℕ),
    CycleNonnegative A.graph f → (∀ a ∈ A.graph, (pairing f a.change).natAbs ≤ M) →
    let B := capacity A f M
    let H := liftInstance A f B
    (Reachable H ↔ Reachable A) ∧ (∀ n, Short H n ↔ Short A n) ∧
    H.graph.length ≤ A.graph.length*(2*B+1) ∧
    H.size ≤ (2*B+1)*(A.size+2*(A.graph.length+1)*(B.size+1)) ∧
    (∀ p w, Walk H.graph p w p → cost f w = 0)

end VASS.Ordinary.Store
