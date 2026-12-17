import Proofs.Upper.ScanBatch.Band

namespace VASS.Ordinary.Raw.Terminal

open ScanTask

theorem scan_batch : ScanBatch := by
  obtain ⟨a,b,h⟩ := ScanTask.select
  refine ⟨a,b,?_⟩
  intro I fi d Z L R hd hr hv hH n U
  by_cases he : ∃ i, (Z i).Drop U
  · exact .inl he
  let N := Scan.width d (Fintype.card I * scanCost d)
  rcases reserve hr hv N (Scan.width_pos ..) with hf | ⟨p,hp,hA⟩
  · exact (he hf).elim
  have hu : R (p+N) ≤ U := (hr.monotone hp).trans (Nat.le_add_right ..)
  have hs (i : I) : Scales.Request d p (p+N) (scanCost d) (result L U a b R (Z i)) := by
    obtain ⟨A,h'⟩ := hA i
    exact h hd hr.monotone hu (hv i) (hH i) (fun e => he ⟨i,e⟩) h'
  obtain ⟨x,_,hx,hx'⟩ := collect hr.monotone le_rfl hs
  exact .inr ⟨x,hx.trans_le hp,hx'⟩

end VASS.Ordinary.Raw.Terminal
