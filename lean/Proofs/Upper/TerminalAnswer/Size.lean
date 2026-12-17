import Statements.TerminalAnswer
import Proofs.Upper.Gap.Estimates
import Proofs.Upper.Family.Simultaneous

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

variable {I J H X Y : Type} {U : I → Type} {d N P R W S Q T M B A l r : ℕ}
    {s c : I → ℕ} {F : Family I X J H U d s c} {x u h v : X → ℕ}
    [Fintype X]

open Gap

theorem Scale.reserve (h : Scale P R W S Q T) : 2^R*S ≤ Q := by
  have he : S ≤ S^128 := by
    have hh := h.positive
    simpa using Nat.pow_le_pow_right (show 0 < S by omega) (show 1 ≤ 128 by decide)
  exact (Nat.mul_le_mul_left _ he).trans h.affine

theorem bit_cost (hn : 0 < N) (hp : 256*N*N ≤ P) :
    N + (4*N+boxBits N) ≤ P ∧ 4*N + boxBits (4*N) ≤ P := by
  have := Nat.le_mul_of_pos_left N hn
  unfold boxBits
  simp only [add_mul,mul_assoc,Nat.mul_left_comm N 4] at hp ⊢
  omega

theorem direction_cost (h : Scale P R W S Q T) (hn : 0 < N) (hp : 256*N*N ≤ P)
    (ha : A ≤ N) (hm : M ≤ 2^N) :
    N * Family.solutionBound (2*A) M ≤ S := by
  have hh := box_bound (hi := le_refl (4*N)) (hj := le_refl (4*N))
  have hb : Family.solutionBound (2*A) M ≤ 2^boxBits (4*N) :=
    (box_mono (by omega) (by omega) (hm.trans (exp_mono (by omega)))).trans hh
  apply (Nat.mul_le_mul ((show N ≤ 4*N by omega).trans (exp _)) hb).trans
  rw [← pow_add]
  exact (exp_mono (bit_cost hn hp).2).trans h.data

theorem base_cost (h : Scale P R W S Q T) (hn : 0 < N) (hp : 256*N*N ≤ P)
    (ha : A ≤ N) (hb : B ≤ N) :
    2^(R+N) * coefficientFactor A B (2^N) ≤ 2^R*S := by
  have hh := Nat.mul_le_mul_left (2^(R+N)) (factor_bound ha hb).1
  rw [← pow_add,add_assoc,pow_add (2:ℕ) R (N+(4*N+boxBits N))] at hh
  exact hh.trans (Nat.mul_le_mul_left _ ((exp_mono (bit_cost hn hp).1).trans h.data))

theorem Scale.errors (h : Scale P R W S Q T) (hn : 0 < N) (hp : 256*N*N ≤ P)
    (ha : Fintype.card X ≤ N) (hu : Bounded (2^R*S) u)
    (a : X → ℤ) (hb : ∀ i, (a i).natAbs ≤ 2^N) :
    (read a u).natAbs ≤ Q := by
  have hs := (exp_mono (show N ≤ P by have := (bit_cost hn hp).1;omega)).trans h.data
  have h₀ := h.positive
  have h₁ := (ha.trans (exp N)).trans hs
  refine (read_bound hb hu).trans ((Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ hs)).trans ?_)
  calc
    _ = 2^R*S^3 := by ring
    _ ≤ 2^R*S^128 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := h.affine

end VASS.Ordinary.Raw.Terminal
