import Proofs.Upper.ActualLedger.Offer
import Proofs.Upper.SharedPeaks.Theorem
import Proofs.Upper.SelectionScan.Theorem

/-! A payment at the selected peaks gives every required prefix test and the full endpoint estimate. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

theorem ActualLedger.part {M T : ℕ} (ha : ActualLedger G H C E m)
    (hc : C.Good G s h U) (ht : T ≤ h) (hp : Payment G J C E M T m) :
    Scales.Part G J C E M T := by
  obtain ⟨t,hu,hn,he,hpaid⟩ := hp
  refine ⟨t,shared_peaks _ _ _ _ _ _ _ _ hc ht hu,hn,?_,?_⟩
  · intro i hi u v huv
    change t = u ++ v at huv
    have hsub : u.map Site.move <+: t.map Site.move := ⟨v.map Site.move,by rw [huv,List.map_append]⟩
    have h := hpaid _ hsub i hi
    change 0 ≤ (C.start.stock i : ℝ) + E + billSum u i at h
    linarith
  · intro i
    change |(C.start.stock i : ℝ) + (t.map Site.move).sum i - C.finish.stock i| ≤ E
    rw [he]
    exact ha.finish i

end VASS.Ordinary.Raw.Terminal.Outer
