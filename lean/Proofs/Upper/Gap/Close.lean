import Proofs.Upper.Gap.Model

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

open Model

variable {c : ℕ} {H : Model d}

theorem close (h : FitsGap H s c P R T) (hd : d ≤ P) (hs : s.size ≤ P)
    (hx : Bounded P s.first) (hy : Bounded P s.last)
    (hr : 2*extra (width P) ≤ R) (ht : portLimit R < T) :
    s.Closed (lengthBudget c P R*s.size) := by
  classical
  let N := width P
  have hp : P ≤ N := Nat.le_add_left ..
  have hp' : P ≤ 2^(R+N) := (hp.trans (Nat.le_add_left _ R)).trans (exp _)
  have ha : Fits (2^N) H.locked := by
    rintro (j|i|i) a
    · exact (h.coeff _ _).trans (exp_mono hp)
    · exact one_fits _ _ (Nat.pow_pos (by decide))
    · exact one_fits _ _ (Nat.pow_pos (by decide))
  have hw : SmallReadings (2^(R+N)) H.locked H.old := by
    rintro (j|i|i)
    · exact (h.rhs j).trans (exp_mono (Nat.add_le_add_left hp R))
    · rw [locked,read_one,Int.natAbs_natCast]
      rw [← h.start] at hx;exact (hx i).trans hp'
    · rw [locked,read_one,Int.natAbs_natCast]
      rw [← h.finish] at hy;exact (hy i).trans hp'
  have hi : Fintype.card H.X ≤ N :=
    (h.cols.trans (Nat.mul_le_mul_left _ hs)).trans (Nat.le_add_right ..)
  have hj : Fintype.card (H.R ⊕ Fin d ⊕ Fin d) ≤ N := by
    have := h.rows.trans (Nat.mul_le_mul_left _ hs)
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    unfold N width
    omega
  obtain ⟨v,hv,hw',hm⟩ := select hi hj ha hw hr ht
  have h₁ : H.input v = s.first := by
    rw [← h.start]
    funext i
    have e := hv (.inr (.inl i))
    rw [locked,read_one,read_one] at e
    exact Int.ofNat_inj.mp e
  have h₂ : H.output v = s.last := by
    rw [← h.finish]
    funext i
    have e := hv (.inr (.inr i))
    rw [locked,read_one,read_one] at e
    exact Int.ofNat_inj.mp e
  have he : 2^R*P ≤ 2^(R+N) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (hp.trans (exp _))
  have hk := h.restore v (fun j => hv (.inl j)) hw' (fun i h => he.trans (hm i h))
  rw [h₁,h₂] at hk
  exact hk

end Gap
end VASS.Ordinary.Raw.Chain
