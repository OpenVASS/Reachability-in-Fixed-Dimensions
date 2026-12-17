import Proofs.Upper.Playback.Cost
import Proofs.Upper.Playback.Envelope
import Proofs.Upper.Playback.Theorem

namespace VASS.Ordinary.Travel

open ReturnBits Raw.Chain

theorem return_bits : ReturnBits := by
  obtain ⟨c,hc⟩ := ReturnBits.uniform
  refine ⟨c,?_⟩
  intro d L V M B hb hl hv hm Z
  have h : B ≤ 2^(B+1) := (Gap.exp B).trans (Gap.exp_mono (by omega))
  have h₀ : ReturnBits.Data L V M (B+1) :=
    ⟨by omega,Size.one ((show 3 ≤ B+1 by omega).trans (Gap.exp _)),Size.one (hl.trans h),
      Size.one (hv.trans h),Size.one hm⟩
  have he : 1 + vertices d + ends d + pieces d + tours d ≤ elementary c d := hc d
  have ha := (h₀.piece d).inc (b := elementary c d) (by omega)
  have ht := (h₀.tour d).inc (b := elementary c d) (by omega)
  exact ⟨(h₀.lifted d).1.inc (b := elementary c d) (by omega),
    (h₀.lifted d).2.inc (b := elementary c d) (by omega),ha,ht,
    fun _ hE => ReturnBits.cost hE (Nat.pow_pos (by decide))
      (h₀.bound.inc (b := elementary c d) (by omega)) ha ht⟩

end VASS.Ordinary.Travel
