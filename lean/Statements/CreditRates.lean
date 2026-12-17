import Statements.PendingChoice

/-! RR §5.1. A common integer J bounds the number of fragments,
the inverse incoming parameters, the prefix cost, the number of
shares and the ratio to the smallest high threshold. A fixed
power then suffices for all new reciprocals, independently of
the actual positive distance of a marked fragment. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer Outer.Alphabet

noncomputable def fraction (J : ℕ) : ℝ := 1/(2*((J:ℝ)+1))

def creditSize (J : ℕ) := (2*(J+1))^7

def CreditRates : Prop :=
  ∀ {d C K J N ℓ : ℕ} (B : Thresholds) (Z : Reservation d) (r U H : ℝ),
    let δ := fraction J
    let F := Z.part (1/((N:ℝ)+1))
    B.Valid d C K U H → Z.Sized J → 1 ≤ C → C ≤ J → K ≤ J → N ≤ J → ℓ ≤ d →
    0 < r → r ≤ B.small ℓ 0 →
    ∃ β, 0 ≤ β ∧ β ≤ δ ∧ (C:ℝ) * (β*U) ≤ F.share*F.limit*r ∧
      δ^7*r ≤ δ*(β*B.high ℓ)

open scoped Classical in
def NewSponsor : Prop :=
  ∀ {d P L J : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (T : Finset (Fin d)) (x : Stock d) (B : Thresholds) (D : Finset (Kind d P))
    (funds : List (Sponsor d P)) (τ : Kind d P) (Y : View d P)
    (β : ℝ) (w : List (View d P)),
    let δ := fraction J
    let M := B.high τ.2.1
    creditSize J ≤ L → 0 ≤ β → 0 ≤ M → Y.item.Valid G A → τ ∈ active V T x B D Y →
    δ^7 * charge V x τ ≤ δ*(β*M) → Covered V T x B D funds δ L w →
    ∃ E : Sponsor d P, E.visit = Y.item ∧ (∀ i ∈ τ.1, E.cap i = 0) ∧
      (∀ i ∈ T \ τ.1, E.cap i ≤ β*M) ∧
      Covered V T x B (D.erase τ) (E::funds) δ L w

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
