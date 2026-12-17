import Proofs.Upper.Peeling.Batch

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet} {a b : ℤ}

theorem cover (hs : Steps n d) (a : ℤ) (N : ℕ) (m : ℕ → ℕ) (hk : k < n) :
    (batch N (clamp a N d m)).2.2 k ≤ m k ∧
      (d k = 0 → (batch N (clamp a N d m)).2.2 k = 0) := by
  have h₁ := total_height hs a N m hk
  rw [score_next,total_height hs a N m hk.le] at h₁
  have he : clamp a N d m (k+1) = min N ((a : ℤ)+score d m k + (m k : ℤ)*d k).toNat := by
    simp [clamp,score_next,add_assoc]
  have h₂ : clamp a N d m k = min N ((a : ℤ)+score d m k).toNat := rfl
  rcases hs k hk with h|h|h
  · simp [h] at h₁ he ⊢
    omega
  · have hh : clamp a N d m (k+1) = clamp a N d m k := by rw [he,h₂,h];simp
    have hu : (batch N (clamp a N d m)).2.2 k = 0 := by
      rw [batch,Prod.snd_sum,Prod.snd_sum,sum_apply]
      simp [horizontal,jump,level,hh]
    exact ⟨by omega,fun _ => hu⟩
  · simp [h] at h₁ he ⊢
    omega

end VASS.Ordinary.Raw.Reward.Layers.Peel
