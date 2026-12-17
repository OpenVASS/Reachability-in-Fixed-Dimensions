import Proofs.Upper.CommonGap.Risks

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {I J : Type} {d n a b c e g k l u X Y H : ℕ} {f : Finset ℕ} {Y₀ : Site d}
    {P R W K S Q T B A D L V U M E t r i j : ℕ}

open Bounds

def degree (a N : ℕ) := elementary a N*(N+1) + spacing N + N + 2

theorem gap_bound (a : ℕ) : ∃ c, ∀ N, Gap.maximum (degree a N) ≤ elementary c N := by
  have h := elementary_start (id : ℕ → ℕ)
  have hs := h.add (.const 1)
  have hd := ((((h.elementary a).mul hs).add ((Within.const 1024).mul hs)).add h).add (.const 2)
  have hp := ((Within.const 4).mul hd).add (.const 12)
  exact (hd.add (.const 2)).pow (hp.pow ((hd.mul hd).add (.const 1)))

theorem counts (a L W k : ℕ) (hd : d ≤ L) :
    1+elementary a L+d ≤ degree a (L+W+k) ∧ L ≤ degree a (L+W+k) := by
  let N := L+W+k
  have h₁ := elementary_mono a (show L ≤ N by unfold N;omega)
  have h₂ := Nat.le_mul_of_pos_right (elementary a N) (show 0 < N+1 by omega)
  change 1+_+d ≤ degree a N ∧ L ≤ degree a N
  have : d ≤ N := by unfold N;omega
  unfold degree;omega

structure Params (a L W k B R : ℕ) : Prop where
  base : L+W+k+2 ≤ B
  degree : elementary a L ≤ B
  power : B ≤ B^(elementary a L)
  room : spacing W * ((B^(elementary a L))^(k+1)) ≤ R

theorem parameters (hl : 1 ≤ L) (hb : degree a (L+W+k) ≤ B)
    (hr : B^(degree a (L+W+k)) ≤ R) : Params a L W k B R := by
  let N := L+W+k
  have hN : L ≤ N := by unfold N;omega
  have h₁ := (counts a L W k le_rfl).1.trans hb
  have h₂ : 0 < elementary a L := hl.trans ((Nat.le_add_right ..).trans (elementary_ge a L))
  have h₃ : N+2 ≤ B := by change degree a N ≤ B at hb;unfold degree at hb;omega
  have h₄ : 0 < B := by omega
  have h₅ : spacing W ≤ B := by
    have he : spacing W ≤ spacing N := by unfold spacing N;omega
    change degree a N ≤ B at hb;unfold degree at hb;omega
  refine ⟨h₃,by omega,by simpa using Nat.pow_le_pow_right h₄ h₂,?_⟩
  rw [← pow_mul,mul_comm (spacing W)]
  refine (Nat.mul_le_mul_left _ h₅).trans ?_
  rw [← pow_succ]
  refine (Nat.pow_le_pow_right h₄ ?_).trans hr
  have hh := Nat.mul_le_mul (elementary_mono a hN) (show k+1 ≤ N+1 by unfold N;omega)
  change _ ≤ degree a N
  unfold degree;omega

theorem Params.enough (h : Params a L W k B R) :
    B ≤ (B^(elementary a L))^(k+1) ∧ B^(elementary a L) ≤ R ∧ 0 < R := by
  have hb := h.base
  have h₀ : 0 < B^(elementary a L) := Nat.pow_pos (by omega)
  have h₁ : B^(elementary a L) ≤ (B^(elementary a L))^(k+1) :=
    by simpa using Nat.pow_le_pow_right h₀ (show 1 ≤ k+1 by omega)
  have hh := (Nat.le_mul_of_pos_left _ (show 0 < spacing W by unfold spacing;omega)).trans h.room
  exact ⟨h.power.trans h₁,h₁.trans hh,h₀.trans_le (h₁.trans hh)⟩

end VASS.Ordinary.Raw.Terminal
