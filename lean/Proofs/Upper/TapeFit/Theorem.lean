import Proofs.Upper.TapeFit.Guard
import Proofs.Upper.Peeling.Strip

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset

theorem fit_tape : TapeFit := by
  intro d A G π i j k σ p q L x y w C hp hp' hq _ hσ h hw hc hn S hg hr
  obtain ⟨F,z,hf,hs,hb,hh⟩ :=
    moving_strip A.length L (strip A.length L) p q (x.stock i) (x.stock j)
      A.sign (A.gainAt k σ) A.old hp hq h.direction (fun t ht => by
        rw [gainAt,Int.natAbs_mul,hσ,one_mul]
        exact h.increment t ht k)
      (fun _ ht => zero h hn ht) (allowance h) (profit h hw hσ hg)
  refine ⟨F,z,hf,fun t => (hs t).2.1,
    ⟨old_balance h hc hσ hh,hh.1.le,hh.2.1.le,?_⟩,?_⟩
  · intro l hi hj
    refine ⟨fun hl => ?_,fun _ => min_le_right ..⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh.2.2.2.2) _).trans
      (hr l hi hj hl)
  · intro X Y v hv
    exact h.restore X Y (F.counts v) (sufficient h hc hσ hp' hf hs hb hv) hv.1

end VASS.Ordinary.Raw.Reward.Layers.Tape
