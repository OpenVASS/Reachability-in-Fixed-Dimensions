import Proofs.Upper.DeletionRun.Repeat

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}
variable {n : ℕ}

theorem deletion_run : DeletionRun := by
  intro d I J K O P iK iI iJ iO iP S t A U b θ T E M D R m e h ht he hd
  let q := multiplier S.coeff E (size e) (peaks e)
  have hq : 1 ≤ q := Nat.succ_pos _
  let V := fun s : ℕ => Progress S t A U b θ T E D m e (q^s)
  have start : V 0 e := by unfold V;rw [pow_zero];exact Progress.start he
  have step (s) (x) (_ : s ≤ limit S.coeff E) (hv : V s x)
      (hn : S.coeff * (target A x + peaks x) < size x) :
      ∃ y, V s y ∧ peaks y + S.coeff * size y ≤ peaks x + S.coeff * size x ∧
        (size y < size x ∨ (size y = size x ∧ activeCount y < activeCount x)) := by
    have hp : 0 ≤ ((q^s:ℕ):ℝ)*T := mul_nonneg (Nat.cast_nonneg _) ht
    obtain ⟨y,hy,hg,hc,hj,hl⟩ := stage_step S t A U b θ _ E M D R _ x h hp hv.held hn
    exact ⟨y,⟨hy,hg.trans hv.cost,hc.trans hv.budget⟩,hj,hl⟩
  have rep (s) (x) (hs : s < limit S.coeff E) (hv : V s x) :
      ∃ y, V (s+1) y ∧ size y = q * size x ∧ peaks y ≤ peaks x := by
    refine ⟨amplify q x,?_,size_amplify ..,(peaks_amplify ..).le⟩
    unfold V
    rw [pow_succ']
    apply Progress.amplify hv hq
    intro a
    rw [← pow_succ']
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq hs)).trans (hd a)
  obtain ⟨s,y,hs,hv,hstop⟩ :=
    normalization size peaks (target A) activeCount V S.coeff E e start rep step
  exact ⟨q^s,y,Nat.pow_pos hq,Nat.pow_le_pow_right hq hs,hv.held,hstop,hv.cost,hv.budget,
    (h.reserve (mul_nonneg (Nat.cast_nonneg _) ht) hv.held).1⟩

end VASS.Ordinary.Travel.Pricing.Shorten
