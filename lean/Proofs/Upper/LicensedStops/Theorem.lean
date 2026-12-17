import Proofs.Upper.ScannedInput.Offer

namespace VASS.Ordinary.Raw.Terminal

theorem licensed_input : LicensedInput := by
  obtain ⟨a,ha⟩ := licensed_rule
  refine ⟨a,?_⟩
  intro d l F A T J W V H L P X h U M B N hd hp hl hf hg hj hw hv hc ht hm hn
  apply ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hc ht hm hn
  · exact elementary_mono a (by omega)
  · have := elementary_ge a (L+X+M+B)
    omega
  · exact le_rfl

end VASS.Ordinary.Raw.Terminal
