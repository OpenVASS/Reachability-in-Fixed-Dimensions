import Statements.SplitResidual

/-! A common integral decomposition for the pair in OT Lemma 2 and
the separation of small payments in TM §2. Both the movement at
each position and the sum over all positions retain their signs. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d : ℕ} {I X : Type}

def IntegralChange (v : Stock d) := ∀ i, ∃ z : ℤ, v i = z

inductive SignedBlend (f : X → I) (C : I → Stock d → Prop) (B : ℕ) (cs : List X) :
    List (Stock d) → Prop
  | small {p} : Assigned f C cs p → (∀ v ∈ p, IntegralChange v) →
      travel Finset.univ p ≤ B → SignedBlend f C B cs p
  | scale {p} {α : ℝ} : 0 ≤ α → SignedBlend f C B cs p → SignedBlend f C B cs (scaled α p)
  | add {p q r} : SignedBlend f C B cs p → SignedBlend f C B cs q →
      Together p q r → expense r = expense p + expense q →
      variation r.sum = variation p.sum + variation q.sum → SignedBlend f C B cs r

def SignedRays : Prop :=
  ∃ c, ∀ d n M : ℕ, ∀ {X I : Type} (f : X → I) (C : I → Stock d → Prop)
    (cs : List X) (p : List (Stock d)),
    SmallColumns C M → cs.length ≤ n → Assigned f C cs p →
    SignedBlend f C (Ordinary.elementary c (d+n+M)) cs p

/-- A pair of changes can be chosen integral, subject to
homogeneous conditions inherited by conformal summands. -/
def IntegralPair : Prop :=
  ∃ c, ∀ d M : ℕ, ∀ (C : Stock d → Prop) (P : Stock d → Prop)
    (R D : Finset (Fin d)) (v w : Stock d),
    (∀ v, C v → ∃ a : Fin d → ℤ, (∀ j, (a j).natAbs ≤ M) ∧ liftRow a = v) →
    (∀ v (α : ℝ), 0 < α → Conic C v → P (α • v) → P v) →
    (∀ v w, Conic C v → Conic C w → variation (v+w) = variation v + variation w →
      P (v+w) → P v ∧ P w) →
    Conic C v → Conic C w → P v → P w →
    (∀ i ∈ R, v i = w i) → (∃ i ∈ D, v i ≠ w i) →
    ∃ x y, Conic C x ∧ Conic C y ∧ P x ∧ P y ∧ IntegralChange x ∧ IntegralChange y ∧
      (∀ i ∈ R, x i = y i) ∧ (∃ i ∈ D, 1 ≤ |x i-y i|) ∧
      travel Finset.univ [x,y] ≤ Ordinary.elementary c (d+2+M)

end VASS.Linear.Ledger
