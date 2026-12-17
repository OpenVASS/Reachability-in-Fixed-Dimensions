import Statements.AdvanceStock

/-! GP §2.2. Separate the residual at each occurrence before pooling
equal letters. The small payment includes every movement on D and the
large payment has zero total on R. The actual costs add exactly, so any
unused variation allowance can stay with the large payment. -/

namespace VASS.Linear.Ledger

open Ordered Selection

structure ResidualSplit {d : ℕ} {X I : Type} (f : X → I) (C : I → Stock d → Prop)
    (R D : Finset (Fin d)) (cs : List X) (p q r : List (Stock d)) (E : ℕ) : Prop where
  small : Assigned f C cs q
  large : Assigned f C cs r
  together : Together q r p
  exactCost : expense p = expense q + expense r
  fixed : List.Forall₂ (fun v w => ∀ i ∈ D, v i = w i) p q
  signs : ∀ v ∈ q, ∀ i ∈ D, v i ≤ 0
  silent : ∀ v ∈ r, ∀ i ∈ D, v i = 0
  zero : ∀ i ∈ R, r.sum i = 0
  cost : travel Finset.univ q ≤ E * mass R (variation p.sum)

def SplitResidual : Prop :=
  ∃ c, ∀ d n M : ℕ,
    let E := Ordinary.elementary c (d+n+M)
    ∀ {X I : Type} (f : X → I) (C : I → Stock d → Prop)
      (R D : Finset (Fin d)) (cs : List X) (p : List (Stock d)),
      D ⊆ R → SmallColumns C M → cs.length ≤ n → Assigned f C cs p →
      (∀ v ∈ p, ∀ i ∈ D, v i ≤ 0) →
      ∃ q r, ResidualSplit f C R D cs p q r E

end VASS.Linear.Ledger
