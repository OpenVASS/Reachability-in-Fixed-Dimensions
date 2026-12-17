import Proofs.Upper.AccessGrowth.Expanded

namespace VASS.Ordinary.Travel

variable {N W M h k e a b c d L V n m X Y l z : ℕ} {P : Limits}


theorem peak_mono (hN : 2 ≤ N) (he : W ≤ M) : Peak N X W ≤ Peak N X M :=
  Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) he))

namespace Limits

theorem Bounded.mono (hp : P.Bounded W) (he : W ≤ M) : P.Bounded M := by
  refine ⟨hp.1.trans he,fun N hN => ?_⟩
  exact ⟨(hp.2 _ hN).1.trans (Nat.pow_le_pow_right (by omega) he),
    fun _ => ((hp.2 _ hN).2 _).trans (peak_mono hN he)⟩

theorem Bounded.step (hp : P.Bounded W) (h : Data d l z W) :
    (P.next d l z).Bounded (W^(2^40)) := by
  have hs : Thin W 0 (routeSlope d l z) := Thin.basic h.big h.slope
  have hf : Thin W 0 P.factor := Thin.basic h.big hp.1
  have hg := hs.add ((hf.mul (hf.one.add hf)).add hf)
  refine ⟨(hg.mono (by decide : _ ≤ 40)).size,fun N hN => ?_⟩
  exact ⟨((hp.extra h hN).mono (by decide : 34 ≤ 40)).size,
    fun X => (hp.peak (X := X) h hN).size⟩

theorem bounded_base (h : Data d l z W) : (levels d l z 0).Bounded W := by
  have hw : 3 ≤ W := by
    have := (Nat.le_mul_of_pos_left (5*d+50) (Nat.succ_pos _)).trans h.height
    omega
  refine ⟨Nat.zero_le _,fun N hN => ⟨?_,fun _ => Nat.zero_le _⟩⟩
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < N) hw)
  change N*(1+N) ≤ N^3
  rw [pow_succ',pow_two]
  exact Nat.mul_le_mul_left _ ((by omega : 1+N ≤ 2*N).trans (Nat.mul_le_mul_right _ hN))

def grow (W n : ℕ) := W ^ ((2^40)^n)

theorem bounded_levels (h : Data d l z W) (n : ℕ) :
    (levels d l z n).Bounded (grow W n) := by
  induction n with
  | zero => simpa [grow] using bounded_base h
  | succ n ih =>
    have hm : W ≤ grow W n := Nat.le_self_pow (by positivity) _
    rw [grow,pow_succ,pow_mul]
    exact ih.step (h.mono hm)

end Limits
end VASS.Ordinary.Travel
