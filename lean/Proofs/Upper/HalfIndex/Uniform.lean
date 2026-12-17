import Proofs.Upper.Accounting.Uniform
import Proofs.Upper.Uniform

/-! Use a shared cutoff for the ceiling bound on arbitrary instances
and the floor bound on even widths and strongly connected instances. -/

namespace VASS.Ordinary

def halfCase (d : ℕ) (A : Instance d) :=
  6 ≤ d ∧ (d % 2 = 0 ∨ A.stronglyConnected)

theorem shared_cutoff (he : EvenBound) (ho : OddComponentBound) :
    ∃ c b, ∀ d (A : Instance d) k,
      ((5 ≤ d ∧ k = ceilingIndex d) ∨ (halfCase d A ∧ k = floorIndex d)) →
      (Reachable A → Short A (cutoff k c A.size)) ∧
      ((A.decideWith k c).yes = true ↔ Reachable A) ∧
      (A.decideWith k c).work ≤ cutoff k b A.size := by
  obtain ⟨cCeiling, hCeiling⟩ := he.ceiling
  obtain ⟨cEven, hEven⟩ := he
  obtain ⟨cOdd, hOdd⟩ := ho
  let c := max cCeiling (max cEven cOdd)
  have hCeilingLe : cCeiling ≤ c := le_max_left _ _
  have hEvenLe : cEven ≤ c := (le_max_left _ cOdd).trans (le_max_right cCeiling _)
  have hOddLe : cOdd ≤ c := (le_max_right cEven _).trans (le_max_right cCeiling _)
  obtain ⟨b, hb⟩ := budget_uniform c
  refine ⟨c, b, ?_⟩
  intro d A k h
  have hw : Reachable A → Short A (cutoff k c A.size) := by
    intro hr
    rcases h with ⟨hd, rfl⟩ | ⟨⟨hd, hclass⟩, rfl⟩
    · exact (hCeiling d A hd hr).mono (F_mono _ (Budget.elementary_index hCeilingLe _))
    by_cases heven : d % 2 = 0
    · exact (hEven d A ⟨hd, heven⟩ hr).mono (F_mono _ (Budget.elementary_index hEvenLe _))
    have hodd : oddComponent d A :=
      ⟨by omega, by omega, hclass.resolve_left heven⟩
    exact (hOdd d A hodd hr).mono (F_mono _ (Budget.elementary_index hOddLe _))
  have hk : 2 ≤ k ∧ k ≤ A.size := by
    have hw := A.width_le
    rcases h with ⟨hd, rfl⟩ | ⟨⟨hd, _⟩, rfl⟩
    · unfold ceilingIndex
      omega
    · unfold floorIndex
      omega
  refine ⟨hw, (A.decide_iff _ _).trans ⟨Short.reachable, hw⟩, ?_⟩
  apply le_trans _ (hb _ _ hk.1 hk.2)
  exact Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _

theorem sharp_of_bounds (he : EvenBound) (ho : OddComponentBound) :
    WitnessBound halfCase floorIndex ∧ SearchBound halfCase floorIndex := by
  obtain ⟨c, b, h⟩ := shared_cutoff he ho
  exact ⟨⟨c, fun d A ha => (h d A (floorIndex d) (Or.inr ⟨ha, rfl⟩)).1⟩,
    ⟨c, b, fun d A ha => (h d A (floorIndex d) (Or.inr ⟨ha, rfl⟩)).2⟩⟩

end VASS.Ordinary
