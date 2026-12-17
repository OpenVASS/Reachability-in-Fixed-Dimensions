import Statements.RetainStock

/-! WA §6.4. Keep the old exit requests on R and lower the others.
A backwards choice proves feasibility. Fresh choices on the way
forward protect the actual stock at every cut. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

/-- Only the stocks at boundaries between visits are restricted. -/
def Ceiling (R : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (α : ℝ) :=
  ∀ us, us <+: cs → ∀ i ∈ R, (x+(moves us).sum) i ≤ α

def requestCost (d K n : ℕ) := (d+K+2)^(n+1)

structure Request (T R : Finset (Fin d)) (x y : Stock d) : Prop where
  nonneg : ∀ i ∈ T, 0 ≤ y i
  reduced : ∀ i ∈ T, y i ≤ x i
  exact_on : ∀ i ∈ R, y i = x i

def RequestStock : Prop :=
  ∀ {d P : ℕ} (G : List (Arc d)) (A : Chunk d) (T R : Finset (Fin d)) (K : ℕ),
    1 ≤ K → Retention G A P T K → R ⊆ T →
    ∀ (a b : ℕ) (cs : List (Visit d P)) (x : Stock d) (α : ℝ),
      Visits G A a b cs → Ledger.Paid T x (moves cs) → 0 ≤ α → Ceiling R x cs α →
      let H := requestCost d K cs.length
      ∃ y, Request T R x y ∧ mass T y ≤ H * α ∧
        ∀ z, (∀ i ∈ T, y i ≤ z i) →
          ∃ ds r, Visits G A a b ds ∧ Changes R cs ds r ∧ Ledger.Paid T z (moves ds) ∧
            Regular T K z ds ∧ ∀ D ∈ ds, travel T D.moves ≤ H * α

end Retain
end VASS.Ordinary.Raw.Terminal
