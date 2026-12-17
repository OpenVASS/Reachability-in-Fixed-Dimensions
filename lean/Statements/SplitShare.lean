import Statements.ReservedWord
import Statements.AdvanceSupport

/-! Splitting a permission between successive pieces, including
the nominal rescaling allowed by OT (6). -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

namespace Reservation

variable {d : ℕ}

/-- A fraction of both the deposit and the spending limit. -/
def part (Z : Reservation d) (α : ℝ) : Reservation d :=
  { Z with deposit := scaled α Z.deposit, share := α*Z.share, limit := α*Z.limit }

/-- Scaling the nominal stock scales only the credit. -/
def adjusted (Z : Reservation d) (σ : ℝ) : Reservation d :=
  { Z with credit := σ*Z.credit }

end Reservation

def SplitShare : Prop :=
  ∀ {d a b i j L M k : ℕ} (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T D : Finset (Fin d)) (x y : Stock d) (p q : List (Stock d))
    (α σ : ℝ),
    Z.Ready G A V T x a b p L → D ⊆ T → rankOn V D = rankOn V T →
    a ≤ i → j ≤ b → Represents V D (y - σ • x) → Budget Z.cone (scaled σ p) q →
    0 < σ → σ ≤ 1 → 0 < α → α ≤ 1 → 1 ≤ (k : ℝ)*α → (L+1)*k ≤ M+1 →
    ((Z.part α).adjusted σ).Ready G A V D y i j q M

def MergeShare : Prop :=
  ∀ {d a b i l c j k n L h : ℕ} (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T : Finset (Fin d)) (x : Stock d) (p q : List (Stock d)) (α β : ℝ),
    0 ≤ α → 0 ≤ β → i ≤ l →
    (Z.part α).Plan G A V T x a i p c j k L h →
    (Z.part β).Plan G A V T (x+p.sum) l b q c j n L h →
    (Z.part (α+β)).Plan G A V T x a b (p++q) c j (k+n) L h

end VASS.Ordinary.Raw.Terminal.Redemption
