import Statements.MixedGapsAt
import Statements.MixedOffers

/-! A joint call with inherited intervals. Only ordinary leaves are
subject to the rank cap. An answer fixes one site budget, one lower
scale and one ceiling for all inherited occurrences. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear

namespace Tree

variable {d : ℕ} {α : Type}

structure Input (F : α → Journey d) (r L : ℕ) (t : Tree d α) : Prop where
  pos : 0 < L
  dim : d ≤ L
  ready : t.ReadyAt F r L
  size : (t.body F).size ≤ L
  first : Bounded L (t.body F).first
  last : Bounded L (t.body F).last

def Answer (F : α → Journey d) (L K : ℕ) (t : Tree d α) :=
  ∃ M s, L ≤ M ∧ M ≤ s ∧ s ≤ K ∧
    ((∀ i ∈ t.items, Provides (F i) M s K) → (t.body F).Closed K)

end Tree

/-- The caller can decide how to handle each inherited interval
after seeing the parameters of the lower call. -/
def Carry (r : ℕ) (pay : ℕ → ℕ) :=
  ∀ {d L : ℕ} {α : Type} (F : α → Journey d) (t : Tree d α),
    t.Input F r L → ∃ K ≤ pay L, t.Answer F L K

def CarryBase : Prop :=
  ∃ c, Carry 4 (elementary c)

def CarryFive : Prop :=
  ∃ c, Carry 6 (cutoff 3 c)

end VASS.Ordinary.Raw.Terminal.Mixed
