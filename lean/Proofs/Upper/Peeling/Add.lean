import Proofs.Upper.Peeling.Theorem
import Statements.MovingStrip

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {n k j p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet} {S : Key → Packet} {F : Frame} {v : Key → ℕ}

theorem score_bound (hg : ∀ i < n, (g i).natAbs ≤ L) (hr : ∀ i < n, r i ≤ M)
    (hk : k ≤ n) : (score g r k).natAbs ≤ k*(M*L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [score_next,Nat.succ_mul]
    refine (Int.natAbs_add_le ..).trans (Nat.add_le_add (ih (by omega)) ?_)
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hr _ hk) (hg _ hk)

theorem Inside.add (hp : Inside n d P) (hq : Inside n d Q) : Inside n d (P+Q) := by
  intro k hk
  have := hp k hk
  have := hq k hk
  rw [Prod.fst_add,Prod.snd_add,Prod.snd_add,Prod.fst_add,score_add]
  omega

theorem Inside.nsmul (hp : Inside n d P) (a : ℕ) : Inside n d (a • P) := by
  induction a with
  | zero => simp [Inside]
  | succ a ih =>
    rw [succ_nsmul]
    exact ih.add hp

theorem Frame.inside (hh : ∀ t, Inside n d (F.column t)) (v : Key → ℕ) :
    Inside n d (F.packet v) :=
  Inside.sum (fun t _ => (hh t).nsmul _)

theorem Protects.add (h : Protects n T p q X Y d m x y r) (hp : Inside n d P) :
    Protects n T p q X Y d m (x+p*P.1) (y+q*P.2.1) (r+P.2.2) := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := h j hj
  obtain ⟨h₃,h₄⟩ := hp j hj
  rw [score_add]
  constructor
  · apply h₁.trans
    have hh := mul_le_mul_of_nonneg_left h₃ (Int.natCast_nonneg p)
    rw [mul_neg] at hh
    simp only [left,Nat.cast_add,Nat.cast_mul,mul_add]
    omega
  · apply h₂.trans
    have hh := mul_le_mul_of_nonneg_left h₄ (Int.natCast_nonneg q)
    simp only [right,Nat.cast_add,Nat.cast_mul,mul_add]
    omega

end VASS.Ordinary.Raw.Reward.Layers
