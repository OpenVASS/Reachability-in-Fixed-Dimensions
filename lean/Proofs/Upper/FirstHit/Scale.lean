import Proofs.Upper.FirstHit.Join

namespace VASS.Ordinary.Travel

variable {N W M h k e a b c d L V n m X Y l z : ℕ} {P : Limits}

namespace First

def degree (W : ℕ) := W^(2^40)

def size (W N : ℕ) := N + N^W + Nat.size (request W (N^W) N 0 (2^N))

def threshold (W N X : ℕ) := Peak (size W N) X W

theorem enlarge (W : ℕ) : W ≤ degree W := Nat.le_self_pow (by positivity) _

theorem size_ge (W N : ℕ) : N ≤ size W N := by unfold size;omega

theorem extra_le (W N : ℕ) : N^W ≤ size W N := by unfold size;omega

theorem request_le (W N : ℕ) : request W (N^W) N 0 (2^N) ≤ 2^size W N :=
  (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))

theorem size_bound (hW : 2 ≤ W) (hN : 2 ≤ N) : Poly W N 4 (size W N) := by
  have hn := Poly.base hW hN
  have ha := Poly.bound hW hN (le_refl (N^W))
  have ht := hn.one.add (Poly.constant hW hN (le_refl W))
  rw [size,request,Nat.add_zero]
  exact (hn.add ha).add (((ht.add (ha.add hn)).add hn).lower (bit_amount ..))

theorem fee (hW : 2 ≤ W) (hN : 2 ≤ N) :
    W*(N^W+N)+(size W N)^W+N^W ≤ N^(degree W) := by
  have hn := Poly.base hW hN
  have ha := Poly.bound hW hN (le_refl (N^W))
  have hw : Thin W 0 W := Thin.basic hW le_rfl
  have ht := (size_bound hW hN).pow hw
  have he := (Poly.constant hW hN (le_refl W)).mul (ha.add hn)
  exact (((he.add ht).add ha).mono (by decide : _ ≤ 40)).size

theorem factor (hW : 2 ≤ W) : W*(1+W)+W ≤ degree W := by
  have hw : Thin W 0 W := Thin.basic hW le_rfl
  exact (((hw.mul (hw.one.add hw)).add hw).mono (by decide : _ ≤ 40)).size

theorem threshold_le (hW : 2 ≤ W) (hN : 2 ≤ N) :
    threshold W N X ≤ Peak N X (degree W) ∧
      Peak N (threshold W N X) W ≤ Peak N X (degree W) := by
  have ht := Tall.peak hW (hN.trans (size_ge W N)) (le_refl (Peak (size W N) X W))
  have hu := ht.subst (size_bound hW hN) (Tall.initial (X := X) hW hN)
  have he := (Tall.peak hW hN (le_refl (Peak N (threshold W N X) W))).subst
    (Poly.base hW hN) hu
  exact ⟨(hu.mono (by decide : _ ≤ 40)).size,(he.mono (by decide : _ ≤ 40)).size⟩

end First
end VASS.Ordinary.Travel
