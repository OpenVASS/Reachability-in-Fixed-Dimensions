import Statements.PlainSelection

/-! SH. Every recipient gets a fraction of the whole reserved
suffix. At each visit the replacement agrees with this fraction
on the original tests. The account retains the full physical cost. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P : ℕ}

def PayAt (T : Finset (Fin d)) (α : ℝ) (F : Visit d P) (z : Stock d) :=
  F.letter.admits z ∧ ∀ i ∈ T, z i = α*F.moves.sum i

def Payment (T : Finset (Fin d)) (cs : List (Visit d P)) (α : ℝ)
    (p q : List (Stock d)) :=
  ∃ u, List.Forall₂ (PayAt T α) cs u ∧ Preserves (p++scaled α (moves cs)) (q++u)

/-- A reservation backed by one actual visit. -/
def deposit (T : Finset (Fin d)) (F : Visit d P) : Reservation d :=
  ⟨P,F.letter,T,F.moves,0,1,1⟩

def SuffixPayment : Prop :=
  (∀ {d P a b : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (T R : Finset (Fin d)) (cs : List (Visit d P)) (F : Visit d P)
    (α : ℝ) (p q : List (Stock d)),
    Visits G A a b cs → F ∈ cs → 0 ≤ α → R ⊆ T → rankOn V R = rankOn V T →
    ((deposit T F).part α).Settles V R p q → Payment T cs α p q) ∧
  (∀ {d P : ℕ} (T : Finset (Fin d)) (cs : List (Visit d P)) (α β : ℝ)
    (p q p' q' : List (Stock d)),
    0 ≤ α → 0 ≤ β → Payment T cs α p q → Payment T cs β p' q' →
    Payment T cs (α+β) (p++p') (q++q')) ∧
  (∀ {d P a b : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (cs : List (Visit d P)) (α : ℝ) (p q : List (Stock d)) (x : Stock d),
    Visits G A a b cs → 0 ≤ α → α ≤ 1 → Payment T cs α p q →
    Ledger.Paid T x (p++moves cs) → Ledger.Paid T x q →
    ∃ u, Assigned Visit.letter Letter.generates cs u ∧
      Preserves (p++moves cs) (q++u) ∧ Ledger.Paid T x (q++u))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
