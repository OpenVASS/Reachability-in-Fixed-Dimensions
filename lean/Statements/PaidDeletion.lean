import Statements.WholeDeletion

/-! The whole-or-individual decision of WA D.6. The common rows A
include the equations modulo the private spaces and the total copied
change. The local rows U measure deviation from the refined spaces.
Their scale is charged explicitly for an individual deletion. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d : ℕ} {I J K O P : Type}

def fits (Q : K → Query d J) (f : K → List (Arc d)) :=
  ∀ a, f a ⊆ (Q a).graph

def rowsBound [Fintype O] (Q : K → Query d J) (A : K → O → Arc d → ℤ) (C : ℕ) :=
  ∀ a x, x ∈ (Q a).graph → normI (fun i => A a i x) ≤ C

def queries (t : K → Term d I J) := fun a => (t a).query

def localSize [Fintype P] [Fintype K] (U : K → P → Arc d → ℤ) (f : K → List (Arc d)) :=
  ∑ a, normI (fun i => reading (U a i) (f a))

def targetWeight (C : ℕ) := (C+1)*C

def fee (C : ℕ) := (targetWeight C + 1) * (C*C)

def threshold (C : ℕ) := (C+1) * fee C

variable [Fintype I] [Fintype K] [Fintype O] [Fintype P]

noncomputable def pairing (t : K → Term d I J) (f : K → List (Arc d)) (a : K) : ℝ :=
  (t a).price ⬝ᵥ readings (t a).map (f a)

structure Static (t : K → Term d I J) (A : K → O → Arc d → ℤ)
    (U : K → P → Arc d → ℤ) (B C : ℕ) (θ : ℝ) : Prop where
  count : Fintype.card K ≤ C
  bound : B ≤ C
  common : rowsBound (queries t) A C
  localRows : rowsBound (queries t) U C
  cancel : ∀ f, fits (queries t) f → lengthSum f ≤ B → observe A f = 0 →
    (∑ a, pairing t f a) = 0
  refine : ∀ f, fits (queries t) f → lengthSum f ≤ B → observe A f = 0 →
    (∀ a, |pairing t f a| ≤ threshold C * θ) → localSize U f = 0

def PaidDeletion : Prop :=
  ∀ {d : ℕ} {I J K O P : Type} [Fintype I] [Fintype K] [Fintype O] [Fintype P]
    (t : K → Term d I J) (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (B C D L : ℕ) (θ : ℝ) (e y : K → Holding d) (f : K → List (Arc d)),
    0 ≤ θ → L ≤ B → Static t A U B C θ →
    (∀ a, (e a).sound (queries t a) D) → Deletion (queries t) A L e y f →
    ∃ (z : K → Holding d) (g : K → List (Arc d)),
      (∀ a, Holding.Revision (queries t a) L (e a) (z a) (g a)) ∧
      1 ≤ lengthSum g ∧ lengthSum g ≤ L ∧
      θ * (targetWeight C * normI (observe A g) + localSize U g : ℕ) ≤ ∑ a, pairing t g a

end VASS.Ordinary.Travel.Pricing.Shorten
