import Statements.ScanProgress
import Statements.Reported

/-! The ordered list of intervals at a simultaneous terminal call.
Withdrawing a mark changes precisely its own occurrence, including
when two different occurrences have the same marks. -/

namespace VASS.Ordinary.Raw.Terminal

open Budget Linear Linear.Ordered Linear.Grouping

noncomputable section

namespace Lineup

variable {d h : ℕ} (L : Lineup d h) (t : Fin h → Tier)

def entry (i : Fin h) : Pending d := ⟨t i,(L.panel i).marks⟩

def pending : List (Pending d) := List.ofFn (L.entry t)

def update (i : Fin h) (l : List (Pending d)) :=
  (L.pending t).take i.val ++ l ++ (L.pending t).drop (i.val+1)

def Decreases (B : ℕ) (i : Fin h) (l : List (Pending d)) :=
  Pending.Change B (L.pending t) (L.update t i l) ∧
    Pending.total B (L.update t i l) < Pending.total B (L.pending t)

def Withdrawal (B M R : ℕ) :=
  ∃ i b j, j ∈ (L.panel i).marks b ∧ (L.panel i).stock b j ≤ markLimit M R ∧
    L.Decreases t B i [(L.entry t i).revoke b j]

end Lineup

def ReportProgress : Prop :=
  ∃ c, ∀ {d h : ℕ} (L : Lineup d h) (t : Fin h → Tier) (B M P R N W S Q T : ℕ)
    (H : (i : Fin h) → History d (L.len i)) (E : Fin h → ℕ),
    0 < N → Scale P R W S Q T → W ≤ 2^M → Lineup.threshold M ≤ P →
    L.Prepared c M R N W S Q T → (∀ i, (L.panel i).Original (H i) M (E i)) →
    L.chain.Closed (Lineup.lengthBound h M N S T) ∨ L.Withdrawal t B M R ∨
    ∃ i m f, (L.panel i).Reported (H i) M R (E i) m f ∧
      ∀ l, Pending.children B (t i) l → L.Decreases t B i l

end
end VASS.Ordinary.Raw.Terminal
