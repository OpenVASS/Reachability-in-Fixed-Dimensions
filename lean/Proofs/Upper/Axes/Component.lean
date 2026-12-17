import Proofs.Upper.Axes.Budget
import Proofs.Upper.Farkas.Odd

/-! A single hyperplane witness obligation suffices for all three
witness statements. It is a special case of the stronger even-rank
route claim, not an axiom or a proved general witness bound. -/

namespace VASS.Ordinary

theorem cutoff_enlarge {a b : ℕ} (h : a ≤ b) (k s : ℕ) :
    cutoff k a s ≤ cutoff k b s :=
  F_mono _ (Price.family.mono h s)

theorem EvenBound.flexible (h : EvenBound) : WitnessBound oddFlexible floorIndex := by
  obtain ⟨c,hc⟩ := flexible_split
  obtain ⟨b,hb⟩ := h.shallow c
  refine ⟨max b c,?_⟩
  rintro d A ⟨⟨hd,ho,hs⟩,hn⟩ hr
  rcases hc A hs hn hr with he|he
  · exact (hb d A ⟨hd,ho,fun _ => he⟩ hr).mono (cutoff_enlarge (le_max_left _ _) _ _)
  exact he.mono ((le_F _ _).trans (cutoff_enlarge (le_max_right _ _) _ _))

theorem HyperplaneBound.component (h : HyperplaneBound) : OddComponentBound := by
  obtain ⟨b,hb⟩ := h.even.flexible
  obtain ⟨c,hc⟩ := h.priced
  refine ⟨max b c,?_⟩
  intro d A hd hr
  by_cases hp : Priced A.graph
  · exact (hc d A ⟨hd.1,hd.2.1,hp⟩ hr).mono (cutoff_enlarge (le_max_right _ _) _ _)
  exact (hb d A ⟨hd,hp⟩ hr).mono (cutoff_enlarge (le_max_left _ _) _ _)

theorem HyperplaneBound.bounds (h : HyperplaneBound) :
    EvenBound ∧ OddComponentBound ∧ CeilingBound := ⟨h.even,h.component,h.ceiling⟩

theorem HyperplaneBound.decisions (h : HyperplaneBound) :
    SearchBound evenCase floorIndex ∧ SearchBound oddComponent floorIndex ∧
    SearchBound allCases ceilingIndex :=
  ⟨h.even.search,h.component.search,h.ceiling.search⟩

end VASS.Ordinary
