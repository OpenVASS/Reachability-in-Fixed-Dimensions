import Proofs.Upper.TapeCode.Rule
import Proofs.Upper.TapeCode.Size

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

theorem coding : Coding := by
  intro d A G π i j k σ p q L x y w C N R hij hp hp' hq hq' hσ h hw hc hn _ hg hr hd hs
  obtain ⟨F,z,hf,hz,ha,he⟩ :=
    fit_tape A G π i j k σ p q L x y w C hp hp' hq hq' hσ h hw hc hn hg hr
  exact Panel.panel_rule G x y _ z N R hd (panel_size h hf hz hs) (accepts ha)
    fun _ _ _ hv => he _ _ _ (admits hij hv)

end VASS.Ordinary.Raw.Reward.Layers.Tape
