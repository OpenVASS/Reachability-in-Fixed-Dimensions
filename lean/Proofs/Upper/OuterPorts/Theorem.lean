import Proofs.Upper.OuterPorts.Active
import Proofs.Upper.OuterPorts.Restore
import Proofs.Upper.FrameStore.Face

namespace VASS.Ordinary.Raw.Terminal

theorem outer_ports : OuterPorts := by
  intro d L F hf M
  obtain ⟨c,hc⟩ := hf.offsets hf.updates
  refine ⟨c,hc,?_⟩
  intro H he
  have hs := Outer.active_supported H
  have hsub : Linear.Ordered.Supported (Outer.activeSet H) (cycleSpace F.graph) :=
    fun v hv => hs v (he hv)
  refine ⟨Outer.activeSet H,⟨hs,Outer.active_responsive H,hc.floor _ hsub,?_⟩,?_⟩
  · intro s x y hp a b k hr
    exact Outer.projected_ports hc he hs hp hr
  · intro J h
    exact Outer.active_unique h.1 h.2.1

end VASS.Ordinary.Raw.Terminal
