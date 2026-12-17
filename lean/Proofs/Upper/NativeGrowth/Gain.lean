import Proofs.Upper.NativeGrowth.Access

namespace VASS.Ordinary.Travel

variable {N h k e a b c d L V M n m X : ℕ}

namespace Thin

def increment (d : ℕ) := accessGrade d + shortPower d + 4*d + 80

theorem returns (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) :
    Thin N (h+accessGrade d+3*d+35)
      (returnSize d L V M (accuracy d L V M)) := by
  have ha : Thin N (h+accessGrade d+3*d+22) (accuracy d L V M) :=
    ((amount_bound hd hl hv hm).mul hv).inc.mono (by omega)
  have hb := hl.cover (d := d) hv hm
  have hr : Thin N (h+accessGrade d+3*d+24) (repeats d L V M (accuracy d L V M)) :=
    (ha.mul hb).inc.mono (by omega)
  have hs : Thin N (h+accessGrade d+3*d+26) (roundSize d L V M (accuracy d L V M)) :=
    (hb.add (hr.mul (hl.piece hv hm))).mono (by omega)
  exact ((hv.mul hs).inc.mul hs).mono (by omega)

theorem local_bound (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V) (hm : Thin N h M) :
    Thin N (h+increment d) (localSize d L V M) :=
  ((amount_bound hd hl hv hm).mul (returns hd hl hv hm).inc).mono (by unfold increment;omega)

theorem levels_bound (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V) (n : ℕ) :
    Thin N (h+n*increment d) (levels d L V n) := by
  induction n with
  | zero => simpa [levels] using hd.one
  | succ n ih =>
    have he := Nat.le_add_right h (n*increment d)
    have ht := returns (hd.mono he) (hl.mono he) (hv.mono he) ih
    rw [Nat.succ_mul,← add_assoc]
    exact (ih.add (hv.mul ht)).inc.mono (by unfold increment;omega)

theorem gain (hd : Thin N h d) (hl : Thin N h L) (hv : Thin N h V) :
    Thin N (h+gainGrade d) (gainSize d L V) := by
  refine ⟨hd.base,Finset.sup_le ?_⟩
  intro n hn
  have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have he := Nat.le_add_right h (n*increment d)
  have ht := local_bound (hd.mono he) (hl.mono he) (hv.mono he) (levels_bound hd hl hv n)
  apply (ht.mono ?_).size
  change h+n*increment d+increment d ≤ h+(d*d+1)*increment d
  rw [add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hn')) _

end Thin

theorem gain_polynomial : GainPolynomial := by
  intro d L V
  have h : 2 ≤ 2+d+L+V := by omega
  have he := Thin.gain (Thin.basic (h := 0) h (by omega : d ≤ _))
    (Thin.basic h (by omega : L ≤ _)) (Thin.basic h (by omega : V ≤ _))
  rw [Nat.zero_add] at he
  exact he.size

end VASS.Ordinary.Travel
