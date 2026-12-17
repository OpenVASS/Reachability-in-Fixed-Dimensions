import Statements.DonorClose

/-! RR (6) and §5.2. The credit is the greatest positive
distance where determination fails, or zero. Only finitely
many comparisons are needed to test a prospective sponsor. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P : ℕ}

def Qualifies (V : Space d) (x : Stock d) (F E : Visit d P) :=
  E.letter = F.letter ∧
  ∀ S : Finset (Fin d), ∀ i, gap V S x ≤ fees F.letter i (allowance F.moves) →
    gap V S x ≤ fees F.letter i (allowance E.moves)

structure Rating (V : Space d) (T R : Finset (Fin d)) (x : Stock d)
    (F : Visit d P) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  above : ∀ S ⊆ R, r < gap V S x → DeterminesAt V T R F.letter F.moves (gap V S x)
  witness : 0 < r → ∃ S ⊆ R, r = gap V S x ∧ ¬ DeterminesAt V T R F.letter F.moves r

def FragmentCredit : Prop :=
  (∀ {d P : ℕ} (V : Space d) (T R : Finset (Fin d)) (x : Stock d) (F : Visit d P),
    ∃ r, Rating V T R x F r ∧ r ≤ gap V R x) ∧
  (∀ {d P L : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (T R : Finset (Fin d)) (x y : Stock d) (F : Visit d P) (B : Sponsor d P)
    (r δ ρ σ : ℝ),
    F.Valid G A → R ⊆ T → y-x ∈ V → Rating V T R x F r →
    Qualifies V x F B.visit → P ≤ L →
    0 < σ → σ ≤ 1 → 0 < δ → δ ≤ 1 → 0 < ρ → ρ ≤ 1 →
    1 ≤ (L+1 : ℝ)*δ → 1 ≤ (L+1 : ℝ)*ρ →
    (B.pledge T δ (σ*r) ρ).Ready G A V R (σ • y) F.first F.last (scaled σ F.moves) L)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
