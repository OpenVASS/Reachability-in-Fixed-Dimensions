import Proofs.Upper.Room.Mark
import Proofs.Upper.Room.Theorem
import Proofs.Upper.ShortCase.Theorem
import Statements.Factors

namespace VASS.Ordinary.Raw.Reward

open Chain

variable {d L b F R : ℕ} {J : Journey d} {π : Price d} {i j k : Fin d} {σ : ℤ}

def cutoff (b : ℕ) := 5*((b+1)*b)

theorem square (hb : 0 < b) (hr : cutoff b ≤ R) :
    ∃ t : ℕ, 0 < t ∧ portLimit R ≤ t*t ∧ t*b ≤ 2^R ∧ (t*b+1)*b ≤ 2^R := by
  let t := (2 : ℕ)^(R-R/5)
  have ht : 0 < t := Nat.pow_pos (by decide)
  have hm : (t*b+1)*b ≤ 2^R := by
    calc
      _ ≤ (t*b+t)*b := Nat.mul_le_mul_right _ (by omega)
      _ = t*((b+1)*b) := by ring
      _ ≤ t*(2^(R/5)) := Nat.mul_le_mul_left _ ((Gap.exp _).trans
        (Gap.exp_mono (by unfold cutoff at hr;omega)))
      _ = 2^R := by unfold t;rw [← pow_add,show R-R/5+R/5 = R by omega]
  refine ⟨t,ht,?_,((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hb)).trans hm,hm⟩
  unfold t portLimit
  rw [← pow_add]
  apply Gap.exp_mono
  omega

theorem large_factors :
    ∃ a, ∀ {d : ℕ} (J : Journey d) (π : Price d) (i j k : Fin d) (σ : ℤ) (L F : ℕ),
      0 < L → d ≤ L → Served L J → Sector J π i j k σ F L →
      let b := elementary a L
      ShallowAt J b ∨ ∀ R, cutoff b ≤ R → 2^R ≤ π.total J.start J.finish →
        2^R ≤ room J i j → ∃ A : Model d, A.Realizes J (b+b) R := by
  obtain ⟨a,ha⟩ := room_rule
  refine ⟨a,?_⟩
  intro d J π i j k σ L F hl hd hj hs b
  by_cases h : ShallowAt J b
  · exact .inl h
  right
  intro R hr hp hw
  have hb : L ≤ b := (Nat.le_add_right ..).trans (elementary_ge ..)
  obtain ⟨t,ht,hsq,hm,hb'⟩ := square (hl.trans_le hb) hr
  have hg := (ha J π i j k σ L F _ hl hd hj hs (hb'.trans hp) (hb'.trans hw)).resolve_left h
  obtain ⟨A,hA⟩ := Chain.encode (s := .visit J) (hl.trans_le hb) (hd.trans hb) (T := t*b) hg
  exact Model.mark hA ht le_rfl hsq hm

end VASS.Ordinary.Raw.Reward
