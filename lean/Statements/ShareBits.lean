import Statements.StockShare
import Statements.RetainStock

/-! The refined alphabet of SH. A mark stores only comparisons with the
distances on the original tests. All cuts up to the paying visit use the
same alphabet, even after an allowance has decreased. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

abbrev Refined (d L : ℕ) (I : Type) :=
  Letter d L × (Finset (Fin d) × I → Bool)

noncomputable def allowance {d : ℕ} (p : List (Stock d)) : Allowance d := (p.sum,expense p)

/-- A row is nonnegative on every tight draw and on every nonnegative
amount of pure variation. -/
def SoundRows {d L : ℕ} {I : Type} (W : Letter d L) (A : I → Allowance d →ₗ[ℝ] ℝ) :=
  (∀ x, W.admits x → ∀ i, 0 ≤ A i (x,variation x)) ∧
  (∀ t : Stock d, 0 ≤ t → ∀ i, 0 ≤ A i (0,t))

noncomputable def refineVisit {d L : ℕ} {I : Type} (H : Space d) (x : Stock d)
    (F : Letter d L → I → Allowance d →ₗ[ℝ] ℝ) (C : Visit d L) : Refined d L I :=
  (C.letter,fun z => decide (gap H z.1 x ≤ F C.letter z.2 (allowance C.moves)))

def ShareBits : Prop :=
  ∀ {d L : ℕ} {I : Type} [Fintype I] [DecidableEq I] (H : Space d) (x : Stock d)
    (F : Letter d L → I → Allowance d →ₗ[ℝ] ℝ) (Ω : Finset (Refined d L I))
    (cs ds : List (Visit d L)),
    (∀ W, SoundRows W (F W)) →
    Greedy.Uses (refineVisit H x F) Ω cs → Greedy.Full (refineVisit H x F) Ω ds →
    Fintype.card (Refined d L I) = Fintype.card (Letter d L) * 2^(2^d * Fintype.card I) ∧
      ∀ C ∈ cs, ∃ B ∈ ds, B.letter = C.letter ∧
        ∀ (D R : Finset (Fin d)) (p : List (Stock d)) (y : Stock d) (ξ : ℝ),
        R ⊆ D → rankOn H R = rankOn H D → Retain.Budget C.letter C.moves p →
        Represents H R (y-x) → 0 < ξ → ξ ≤ 1 →
        Share H D R (F C.letter) y (allowance p) (ξ • allowance B.moves) 0 ξ ξ

end VASS.Ordinary.Raw.Terminal.Redemption
