import Proofs.Upper.CommonScale.Multiple
import Proofs.Upper.CommonScale.Error
import Proofs.Upper.Playback.Bits

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {P R W K S Q T B A D L V U M E t r i j : ℕ}

theorem pool_scale : PoolScale := by
  obtain ⟨c,hc⟩ := return_bits
  refine ⟨c,?_⟩
  intro d L V B P R W hb hl hv hB hP hw hr S Q M E K U
  let Z := 2^((B+1)*elementary c d)
  have hp : 0 < P := by omega
  obtain ⟨hs,hs',_⟩ := enough hp hr
  have h₁ : Z ≤ S := (Gap.exp_mono hP).trans hs'
  have h₂ : V ≤ S := hv.trans (hB.trans ((Gap.exp P).trans hs'))
  have h₃ : 1 ≤ E := Nat.pow_pos (show 0 < S from lt_of_lt_of_le (by decide) hs)
  obtain ⟨_,_,ha,_,hd⟩ := hc d L V M B hb hl hv le_rfl
  obtain ⟨hk,hu⟩ := hd E h₃
  have h₄ : K ≤ S^137 := hk.trans (short hs h₁)
  have h₅ : U ≤ S^137 := hu.trans (short hs h₁)
  have h₆ : 0 < K := multiplier_pos ..
  obtain ⟨t,ht⟩ := scale_rule P R W K hp hw hr h₆ h₄
  exact ⟨t,ht,h₄,h₅,Nat.mul_le_mul (ha.trans h₁) h₂,ht.expense h₂ h₅,
    fun _ _ hD hA => ht.play h₆ h₂ hD hA h₅⟩

end VASS.Ordinary.Raw.Terminal
