import Statements.RepeatedGroups

/-! RR §§3–4.1. A fragment either has a valid lower call
or carries a positive request. The same kind at a later
fragment can fund the request throughout the preceding word. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer Outer.Alphabet
open Greedy Greedy.Marks

variable {d P : ℕ}

noncomputable def charge (V : Space d) (x : Stock d) (τ : Kind d P) :=
  gap V τ.2.2.1 x

structure Request (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (B : Thresholds) (τ : Kind d P) (Y : View d P) : Prop where
  subset : τ.1 ⊆ T
  drop : rankOn V τ.1 + 1 = rankOn V T
  small : mass τ.1 Y.entry ≤ B.small τ.2.1 0
  high : ∀ i ∈ T \ τ.1, B.high τ.2.1 ≤ Y.entry i
  free : FreeOrder (T \ τ.1) Y.entry Y.item.moves
  sector : τ.2.2.1 ⊆ τ.1
  rating : Rating V T τ.1 x Y.item (charge V x τ)
  pos : 0 < charge V x τ
  failure : ¬ DeterminesAt V T τ.1 Y.item.letter Y.item.moves (charge V x τ)
  bits : mark V x Y.item = τ.2.2.2

noncomputable def active (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (B : Thresholds) (D : Finset (Kind d P)) (Y : View d P) : Finset (Kind d P) := by
  classical
  exact D.filter fun τ => Request V T x B τ Y

def Covered (V : Space d) (T : Finset (Fin d)) (x : Stock d) (B : Thresholds)
    (D : Finset (Kind d P)) (funds : List (Sponsor d P)) (δ : ℝ) (L : ℕ)
    (w : List (View d P)) :=
  ∀ Y ∈ w, Financed V T x funds δ L Y.entry Y.item ∨ (active V T x B D Y).Nonempty

def CreditMarks : Prop :=
  ∀ {d P L C N : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (B : Thresholds) (funds : List (Sponsor d P)) (δ U H : ℝ) (w : List (View d P)),
    B.Valid d C N U H → 0 ≤ δ → 2 ≤ rankOn V T → Recorded x w →
    Paid T x (moves (trail w)) → RankFloor V T x (moves (trail w)) H →
    (∀ F ∈ trail w, ShortPiece T (B.high (d+1)) F.moves ∧
      ∃ Y ∈ funds, Qualifies V x F Y.visit) →
    Covered V T x B Finset.univ funds δ L w

open scoped Classical in
def AssignRequest : Prop :=
  ∀ {d P L : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (B : Thresholds) (D : Finset (Kind d P)) (funds : List (Sponsor d P))
    (τ : Kind d P) (Y : View d P) (A : Sponsor d P) (δ ρ : ℝ) (w : List (View d P)),
    τ ∈ active V T x B D Y → A.visit = Y.item → 0 < ρ → ρ ≤ 1 → 1 ≤ (L+1 : ℝ)*ρ →
    (∀ i ∈ T \ τ.1, ρ * charge V x τ ≤ δ * A.cap i) →
    Covered V T x B D funds δ L w →
    Covered V T x B (D.erase τ) (A::funds) δ L w

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
