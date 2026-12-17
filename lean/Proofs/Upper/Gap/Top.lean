import Proofs.Upper.Gap.Scheme
import Proofs.Upper.Single.Theorem

/-! Consequences for a single top component, and the specific
remaining local hypothesis at rank three. -/

namespace VASS.Ordinary

open Raw Raw.Chain

theorem gap_two : GapPorts 2 := scheme_two.gap

theorem gap_top : GapTop := by
  intro k h
  have hw := h.strategy.top
  exact ⟨hw,hw.search,hw.all,hw.search.all⟩

theorem rank_three_consequences : RankThreeConsequences := by
  intro h
  have he : (fun d : ℕ => max 2 (d-1)) = baseIndex 3 := by
    funext d
    unfold baseIndex
    omega
  have hf : (fun d : ℕ => max 2 (d-2)) = topIndex 3 := by
    funext d
    unfold topIndex baseIndex
    omega
  rw [he,hf]
  have ht := h.strategy.top
  exact ⟨h.witness.all,h.witness.search.all,ht.all,ht.search.all⟩

end VASS.Ordinary
