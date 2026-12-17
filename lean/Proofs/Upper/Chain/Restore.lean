import Proofs.Upper.Chain.Execute
import Proofs.Upper.Lattice.Central

/-! Simultaneous correction, proportional rounding and concatenation
for the whole central part of the travel argument. -/

namespace VASS.Ordinary.Central

open Linear

theorem restore : Restore := by
  intro d I _ _ G C V hb hc A δ
  have ha : Fits (G.length*V) A := by
    intro j i
    obtain ⟨p,hp⟩ := (hc i).1
    exact (effect_bound hp.subset j V (fun a h => hb a h j)).trans
      (Nat.mul_le_mul_right _ (hc i).length_le)
  obtain ⟨h,r,c,hd,hi,hs,hp,hD,hfix⟩ := central_correction A _ ha
  refine ⟨h,r,c,hd,hi,hs,hp,hD,?_⟩
  intro x y z u v n W t K E old hplan hz hpar hspace hmod hw hn
  have he (j) : (t j - (effect v j + read (A j) old)).natAbs ≤ W := by
    have e : (z.stock j : ℤ) = x.stock j + effect v j + read (A j) old := hplan.balance j
    have eq : t j - (effect v j + read (A j) old) = (y.stock j : ℤ) - z.stock j := by
      unfold t;omega
    rw [eq]
    exact hw j
  obtain ⟨m,hm,_,hm',hcost⟩ := hfix u v t n W hpar hspace hmod he hn
  have hu : Update C old m K E := by
    constructor
    · intro i
      have hi : ((m i : ℤ) - old i).natAbs ≤ K := hm' i
      omega
    · intro j S
      have g : displacement C old S j - E ≤ (0 : ℤ) + displacement C m S j :=
        hcost j S 0 (displacement C old S j - E) (by
          change displacement C old S j - (E : ℤ) + E ≤ 0 + displacement C old S j
          omega)
      omega
  apply hplan.restore hb hu hz
  intro j
  have e : effect v j + displacement C m Finset.univ j = (y.stock j : ℤ) - x.stock j := hm j
  omega

end VASS.Ordinary.Central
