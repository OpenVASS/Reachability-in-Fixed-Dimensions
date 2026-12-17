import Statements.GapReserve
import Statements.RetainStock

/-! Along a region where the retained mass stays low, every omitted
coordinate stays high. One positive hidden direction suffices. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

def SideFloor : Prop :=
  ∃ c, ∀ {d L : ℕ} (H : Space d) (W T S : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (A : ℝ),
    let K := silentSpace H W
    let B := A / (2*((elementary c (d+L) : ℝ)+1))
    SmallSpace H L → S ⊆ T → rankOn K S + 1 = rankOn K T →
    (∃ b ∈ silentSpace K S, ∀ i ∈ T \ S, 0 < b i) →
    x ∈ K → (∀ z ∈ p, z ∈ K) → Ledger.Paid T x p → Ledger.Floor T x p A →
    (∀ u, u <+: p → mass S (x+u.sum) ≤ B) →
    ∀ u, u <+: p → ∀ i ∈ T \ S, B ≤ x i + u.sum i

def VisitFloor : Prop :=
  ∃ c, ∀ {d L P a e : ℕ} (G : List (Arc d)) (C : Chunk d) (H : Space d)
    (T S : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (A : ℝ),
    let K := silentSpace H C.waiting
    let B := A / (2*((elementary c (d+L) : ℝ)+1))
    SmallSpace H L → S ⊆ T → rankOn K S + 1 = rankOn K T →
    (∃ b ∈ silentSpace K S, ∀ i ∈ T \ S, 0 < b i) →
    x ∈ K → cycleSpace G ≤ H → Visits G C a e cs → Ledger.Paid T x (moves cs) →
    Ledger.Floor T x (moves cs) A → (∀ u, u <+: moves cs → mass S (x+u.sum) ≤ B) →
    ∀ u, u <+: moves cs → ∀ i ∈ T \ S, B ≤ x i + u.sum i

end VASS.Ordinary.Raw.Terminal.Redemption
