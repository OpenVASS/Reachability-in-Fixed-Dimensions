import Statements.Scales
import Proofs.Upper.Linear.Levels
import Proofs.Upper.Accounting.Uniform
import Proofs.Upper.Accounting.Gap

/-! Computing the extra vertex thresholds at every successive
bottom does not add a hierarchy level to the band estimate. -/

namespace VASS.Scan

open VASS.Linear Ordinary Bounds Budget Function

theorem width_bound (a q : ℕ) :
    ∃ c, ∀ s, s+a ≤ elementary c s ∧ q*width s (s*s+4) ≤ elementary c s := by
  have hs : Within (prev (k := 3) le_rfl) id := ⟨0,fun _ => le_rfl⟩
  have h₁ := ((Within.const 4).mul hs).add (.const 8)
  have h₂ := (hs.mul hs).add (.const 4)
  exact (hs.add (.const a)).pair ((Within.const q).mul (h₁.pow h₂))

theorem width_le {d p s : ℕ} (hd : d ≤ s) (hp : p ≤ s) :
    width d (p*d+4) ≤ width s (s*s+4) := by
  apply le_trans (b := width s (p*d+4))
  · exact Nat.pow_le_pow_left (by omega) _
  · exact width_mono _ (Nat.add_le_add_right (Nat.mul_le_mul hp hd) _)

theorem next_strict {k n q : ℕ} (x : ℕ) (h : n < q) :
    (F k)^[n] x < (F k)^[q] x :=
  (F_ge k _).trans ((iterate_succ_apply' (F k) n x).ge.trans
    (iterate_nat_le (le_F k) h x))

theorem scale_bound : ScaleBound := by
  intro b
  obtain ⟨a,ha⟩ := threshold_elementary
  let q := a+b+3
  obtain ⟨c,hc⟩ := width_bound a q
  refine ⟨c,fun k d m p x t request hk hg => ?_⟩
  let s := d+m+p+x+t
  let R := fun l => (F k)^[q*l] (s+a)
  have hs : s+a ≤ R 0 := le_of_eq (by simp [R])
  have he (l : ℕ) : R (l+1) = (F k)^[q] (R l) := by
    simp only [R,Nat.mul_succ,Nat.add_comm (q*l),iterate_add_apply]
  have hr : StrictMono R := strictMono_nat_of_lt_succ fun l => by
    rw [he]
    exact next_strict (k := k) (n := 0) (R l) (by unfold q;omega)
  refine ⟨R,hr,le_trans (by unfold s;omega) hs,fun l => ?_,?_⟩
  · have hu := hs.trans (hr.monotone (Nat.zero_le l))
    have h₁ : a ≤ R l := by omega
    have h₂ : d+m ≤ R l := by unfold s at hu;omega
    have h₃ : t ≤ R l := by unfold s at hu;omega
    have hb : threshold d m (R l) ≤ elementary a (d+m+R l) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans (ha d m _)
    rw [he]
    constructor
    · exact (elementary_paid hk h₁ h₂ hb le_rfl le_rfl).trans_lt
        (next_strict _ (by unfold q;omega))
    · have e := hg (R l)
      rw [max_eq_right h₃] at e
      exact e.trans_lt (next_strict _ (by unfold q;omega))
  · have hb := (hc s).2
    have hw := width_le (d := d) (p := p) (s := s) (by unfold s;omega) (by unfold s;omega)
    have hu := (Nat.mul_le_mul_left q hw).trans hb
    exact iter_both (i := k) (j := k) le_rfl (Nat.le_succ_of_le hu) (hc s).1

end VASS.Scan
