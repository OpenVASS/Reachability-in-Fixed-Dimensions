import Proofs.Upper.Funding.Designate
import Proofs.Upper.Funding.Growth

namespace VASS.Ordinary.Raw

open Chain Funding

theorem log_rule : LogRule := by
  obtain ⟨a,ha⟩ := Reversible.schedule
  obtain ⟨c,hc⟩ := limits a
  refine ⟨c,?_⟩
  intro d J L H i hL hd h hi B
  have ha' := h.paid
  obtain ⟨hl,hv,hs,hw,_⟩ := h
  let k := elementary a L
  have hk : L ≤ k := (Nat.le_add_right ..).trans (elementary_ge a L)
  obtain ⟨h₁,h₂,h₃⟩ := hc L H
  rcases ha J L hd hl hv hs hw ha' (level k H) (Nat.le_add_right ..) with
    hh|⟨s,hz,n,hn⟩
  · exact .inl (hh.mono h₁)
  exact .inr (fun _ hr hm hf =>
    designate s (hd.trans hk) hn hL hl hv hk hw hz hi h₂ h₃ hr hm hf)

end VASS.Ordinary.Raw
