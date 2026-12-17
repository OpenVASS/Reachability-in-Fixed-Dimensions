import Proofs.Upper.LocalGraphs.Theorem

/-! Forget the local graphs when the long word rule already
has an elementary test count in the alphabet alone. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

theorem strip_cells : StripCells := by
  obtain ⟨c,hc⟩ := local_cells
  refine ⟨c,?_⟩
  intro d a b T L G A H i hd hl hv hg hr hs hf
  obtain ⟨B,K,C,hp,hv',hl',hw⟩ := hc G A H i hd hl hv hg hr hs hf
  exact ⟨B,K,C,hp,hv',hl',hw.imp And.left id⟩

end VASS.Ordinary.Raw.Terminal.Outer
