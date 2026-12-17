import Proofs.Upper.OddFrontier.Theorem
import Proofs.Upper.SignedEliminate.Odd

/-! The odd obstruction can be restricted to the residual rank case
without an elementary-bounded signed reading. -/

namespace VASS.Ordinary.OddFrontier

def remainingAfterSigned (c d : ℕ) (A : Instance d) :=
  remaining d A ∧ ¬ oddSignedShallow c d A

theorem full_witness_iff_signed_remaining (c : ℕ) :
    WitnessBound all floorIndex ↔
      EvenBound ∧ WitnessBound (remainingAfterSigned c) floorIndex := by
  constructor
  · intro h
    obtain ⟨he, b, hb⟩ := full_witness_iff.mp h
    exact ⟨he, b, fun d A hd => hb d A hd.1⟩
  · rintro ⟨he, b, hb⟩
    obtain ⟨a, ha⟩ := he.odd_signed_shallow c
    apply full_witness_iff.mpr
    refine ⟨he, max a b, ?_⟩
    intro d A hd hr
    classical
    by_cases hs : oddSignedShallow c d A
    · exact (ha d A hs hr).mono (F_mono _ (Budget.elementary_index (le_max_left a b) _))
    · exact (hb d A ⟨hd, hs⟩ hr).mono (F_mono _ (Budget.elementary_index (le_max_right a b) _))

theorem full_search_from_signed_remaining {c : ℕ} (he : EvenBound)
    (h : WitnessBound (remainingAfterSigned c) floorIndex) : SearchBound all floorIndex := by
  apply WitnessBound.search ((full_witness_iff_signed_remaining c).mpr ⟨he, h⟩)
  intro d A hd
  have := A.width_le
  unfold all at hd
  unfold floorIndex
  omega

end VASS.Ordinary.OddFrontier
