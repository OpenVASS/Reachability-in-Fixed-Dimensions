import Statements.PrefixSupport

/-! RR §5. Each later pool can serve several clients. Their
fractions add at that pool. The same allowance covers a change
throughout a client and the discrepancy carried beyond its exit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P : ℕ}

structure Sponsor (d P : ℕ) where
  visit : Visit d P
  cap : Stock d
  admitted : visit.letter.admits visit.moves.sum
  nonneg : 0 ≤ cap

def deposits (bs : List (Sponsor d P)) := bs.flatMap fun b => b.visit.moves

def buffer (bs : List (Sponsor d P)) := (bs.map Sponsor.cap).sum

def Sponsor.pledge (b : Sponsor d P) (T : Finset (Fin d)) (δ γ ρ : ℝ) : Reservation d :=
  ⟨P,b.visit.letter,T,scaled δ b.visit.moves,γ,δ,ρ⟩

def Sponsor.Returns (T : Finset (Fin d)) (δ : ℝ) (b : Sponsor d P) (y : Stock d) :=
  b.visit.letter.admits y ∧ ∀ i ∈ T, |y i - δ*b.visit.moves.sum i| ≤ δ*b.cap i

def Outlay (T : Finset (Fin d)) (bs : List (Sponsor d P)) (δ : ℝ) (u : List (Stock d)) :=
  List.Forall₂ (Sponsor.Returns T δ) bs u

structure Pending (Z : Reservation d) (V : Space d) (T : Finset (Fin d))
    (bs : List (Sponsor d P)) (δ : ℝ) (x : Stock d) (p q : List (Stock d)) : Prop where
  paid : Ledger.Paid T (x+δ • buffer bs) q
  settle : ∃ u, Outlay T bs δ u ∧ Z.Settles V T (p++scaled δ (deposits bs)) (q++u)

def PendingShares : Prop :=
  (∀ {d P : ℕ} (Z : Reservation d) (V : Space d) (T R : Finset (Fin d))
    (bs : List (Sponsor d P)) (b : Sponsor d P) (δ γ ρ : ℝ)
    (x : Stock d) (p q : List (Stock d)),
    Z.Settles V T [] [] → b ∈ bs → 0 ≤ δ → (∀ i ∈ T \ R, ρ*γ ≤ δ*b.cap i) →
    (b.pledge T δ γ ρ).Settles V R p q → Ledger.Paid R x q → FreeOrder (T \ R) x p →
    Pending Z V T bs δ x p q) ∧
  (∀ {d P : ℕ} (Z : Reservation d) (V : Space d) (T : Finset (Fin d))
    (bs : List (Sponsor d P)) (δ ε α β : ℝ) (x : Stock d) (p q u v : List (Stock d)),
    0 ≤ δ → 0 ≤ ε → 0 ≤ α → 0 ≤ β →
    Pending (Z.part α) V T bs δ x p q → Pending (Z.part β) V T bs ε (x+p.sum) u v →
    Pending (Z.part (α+β)) V T bs (δ+ε) x (p++u) (q++v)) ∧
  (∀ {d P : ℕ} (Z : Reservation d) (V : Space d) (T : Finset (Fin d))
    (bs : List (Sponsor d P)) (δ : ℝ) (x : Stock d) (p q : List (Stock d)),
    Pending Z V T bs δ x p q → ∀ i ∈ T, |q.sum i - p.sum i| ≤ δ*buffer bs i)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
