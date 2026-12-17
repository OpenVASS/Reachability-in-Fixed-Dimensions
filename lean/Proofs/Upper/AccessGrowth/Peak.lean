import Proofs.Upper.AccessGrowth.Polynomial

namespace VASS.Ordinary.Travel

variable {N W M h k e a b c d L V n m X Y l z : ℕ} {P : Limits}


def Tall (W N X h a : ℕ) := ∃ e, Poly W N h e ∧ Thin (N+X) e a

theorem Poly.tall (ha : Poly W N h a) (X : ℕ) : Tall W N X h a := by
  refine ⟨a,ha,⟨ha.expanded.trans (Nat.le_add_right ..),?_⟩⟩
  have hN : 2 ≤ N+X := by have := ha.expanded;omega
  exact (Nat.le_succ _).trans ((pow_two_ge _).trans
    ((Nat.pow_le_pow_left hN _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.le_succ _).trans (pow_two_ge _)))))

namespace Tall

theorem peak (hW : 2 ≤ W) (hN : 2 ≤ N) (h : a ≤ Peak N X W) :
    Tall W N X 0 a :=
  ⟨N^W,Poly.bound hW hN le_rfl,⟨hN.trans (Nat.le_add_right ..),h⟩⟩

theorem size (ha : Tall W N X h a) : a ≤ Peak N X (W^(2^h)) := by
  obtain ⟨e,he,ht⟩ := ha
  exact (ht.mono he.size).size

theorem mono (ha : Tall W N X h a) (he : h ≤ k) : Tall W N X k a := by
  obtain ⟨e,hf,ht⟩ := ha
  exact ⟨e,hf.mono he,ht⟩

theorem initial (hW : 2 ≤ W) (hN : 2 ≤ N) : Tall W N X 0 X :=
  ⟨N,Poly.base hW hN,Thin.basic (hN.trans (Nat.le_add_right ..)) (Nat.le_add_left ..)⟩

theorem add (ha : Tall W N X h a) (hb : Tall W N X k b) :
    Tall W N X (max h k + 1) (a+b) := by
  obtain ⟨s,hs,ht⟩ := ha
  obtain ⟨t,hu,hv⟩ := hb
  have hm : Poly W N (max h k) (max s t) := by
    rcases le_total s t with e|e
    · rw [max_eq_right e];exact hu.mono (le_max_right ..)
    · rw [max_eq_left e];exact hs.mono (le_max_left ..)
  exact ⟨_,hm.inc,ht.add hv⟩

theorem subst (ha : Tall W M Y h a) (hm : Poly W N k M) (hy : Tall W N X n Y) :
    Tall W N X (max (max k n + 1) (max k h + 1) + 1) a := by
  obtain ⟨s,hs,ht⟩ := ha
  obtain ⟨t,hu,hv⟩ := (hm.tall X).add hy
  exact ⟨_,hu.add (hs.subst hm),ht.subst hv⟩

theorem transform (ha : Thin M e a) (hm : Tall W N X h M) (he : Poly W N k e) :
    Tall W N X (max h k + 1) a := by
  obtain ⟨s,hs,ht⟩ := hm
  exact ⟨_,hs.add he,ha.subst ht⟩

end Tall
end VASS.Ordinary.Travel
