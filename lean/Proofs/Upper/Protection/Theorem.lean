import Proofs.Upper.Protection.Budget
import Proofs.Upper.Protection.Permanence

namespace VASS.Ordinary.Travel.Pricing

variable {d L M H R E W D m n q : ℕ} {I J K : Type}
  {t : Term d I J} {b T : ℝ} {w : List (Arc d)}
  {bs cs zs : List (List (Arc d))}

theorem protection : Protection := by
  intro d I J iI iJ t b T L R H W D m w bs ht hm hw hg he hr q hq hd zs hs hz
  have hz' := hz.trans (copies_perm hg.inventory.symm q).subperm
  have hu := residual t.query t.map t.price t.offset b R L H (4*W) m q w bs zs ht.2.2 hm hw
    hg hq hs hz' (hr q hq hd)
  push_cast at hu
  unfold Term.credit at *
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) q)]

theorem testPower_mono {X Y r : ℕ} (hx : X ≤ Y) (hm : m ≤ n) :
    testPower d L H X r m ≤ testPower d L H Y r n := by
  unfold testPower buffer
  dsimp only
  gcongr

theorem Term.protect [Fintype I] [Fintype J] (ht : t.Ready L R b) (hm : 1 ≤ m)
    (hw : t.query.substitute m w) (hg : Grouped t.query w L H bs)
    (he : t.credit b m w ≤ 2*T) (hl : t.query.word.length ≤ M)
    (hr : testPower d L H (D*M) (4*W) D ≤ R) : Protected t b T W D m bs := by
  apply protection t b T L R H W D m w bs ht hm hw hg he
  intro q _ hd
  refine (testPower_mono ?_ hd).trans hr
  have hu := (hw.repeat q).length
  rw [copies_length] at hu
  exact hu.trans (Nat.mul_le_mul hd hl)

end VASS.Ordinary.Travel.Pricing
