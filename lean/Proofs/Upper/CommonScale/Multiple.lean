import Proofs.Upper.CommonScale.Depth

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {P R W K S Q T B A D L V U M E t r i j : ℕ}

theorem multiple (hk : 0 < K) (hl : K ≤ L) :
    ∃ t, L ≤ t*K ∧ t*K ≤ 2*L := by
  let t := (L+K-1)/K
  have h₁ : t*K ≤ L+K-1 := Nat.div_mul_le_self ..
  have h₂ : L+K-1 < (t+1)*K :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at h₂
  exact ⟨t,by omega,by omega⟩

theorem port (hp : 0 < P) (hr : spacing W*P ≤ R) (ht : T ≤ 2*2^(R+R/4)) :
    T * unit R W + quota R W ≤ portLimit R := by
  have hh := residue R W
  have hn := large hr
  have h₁ : quota R W ≤ 2^(R+R/4) := Gap.exp_mono (Nat.sub_le ..)
  unfold depth at hh hn
  have h₂ : T*unit R W ≤ 2^(R+R/4+1+R/spacing W) := by
    rw [pow_add,pow_succ,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_right _ ht
  have h₃ := h₁.trans (Gap.exp_mono (show R+R/4 ≤ R+R/4+1+R/spacing W by omega))
  refine (Nat.add_le_add h₂ h₃).trans ?_
  rw [← mul_two,← pow_succ]
  exact Gap.exp_mono (by omega)

theorem smaller (R W : ℕ) : unit R W ^ 137 ≤ 2^(R+R/4) := by
  have hh := residue R W
  unfold depth at hh
  rw [unit,← pow_mul]
  exact Gap.exp_mono (by omega)

theorem scale_rule : ScaleRule := by
  intro P R W K hp hw hr hk hK
  obtain ⟨t,h₁,h₂⟩ := multiple hk (hK.trans (smaller R W))
  obtain ⟨hs,hp',h₃,h₄⟩ := enough hp hr
  have h₅ := port hp hr h₂
  exact ⟨t,hs,hp',hw.trans ((Gap.exp P).trans hp'),low ..,h₃,h₄,h₄.le.trans h₁,
    h₂.trans (by rw [h₄]),h₅,h₅.trans (radix hp hw hr)⟩

end VASS.Ordinary.Raw.Terminal
