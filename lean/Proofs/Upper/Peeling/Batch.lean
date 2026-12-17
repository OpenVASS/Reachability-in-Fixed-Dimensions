import Proofs.Upper.Peeling.Level

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet} {a b : ℤ}

def batch (N : ℕ) (z : ℕ → ℕ) := ∑ i : Fin N, horizontal (level z i)

theorem batch_first (hz : z 0 ≤ N) : (batch N z).1 = z 0 := by
  rw [batch,Prod.fst_sum]
  exact mass hz

theorem batch_second (hz : z 0 ≤ N) : (batch N z).2.1 = N-z 0 := by
  have h : load (batch N z) = N := by rw [batch,load_sum];simp
  rw [load,batch_first hz] at h
  omega

theorem position (hz : ∀ k ≤ n, z k ≤ N) (he : ∀ i : Fin N, Follows n d (level z i))
    (hk : k ≤ n) : score d (batch N z).2.2 k = (z k : ℤ) - z 0 := by
  have hm (i : Fin N) :
      score d (jump (level z i)) k = ((level z i k).toNat : ℤ)-(level z i 0).toNat := by
    have := sum_step (he i) hk
    unfold value at this
    omega
  rw [batch,sum_gain]
  simp only [horizontal,hm,sum_sub_distrib,← Nat.cast_sum]
  rw [mass (hz _ hk),mass (hz _ (Nat.zero_le _))]

def clamp (a : ℤ) (N : ℕ) (d : ℕ → ℤ) (m : ℕ → ℕ) (k : ℕ) :=
  min N ((a : ℤ)+score d m k).toNat

theorem ceiling (a N d m k) : clamp a N d m k ≤ N := min_le_left ..

theorem legal (hs : Steps n d) (a : ℤ) (m : ℕ → ℕ) (i : Fin N) :
    Follows n d (level (clamp a N d m) i) := by
  intro j hj
  apply falls (m := m) (hs j hj) _ i
  exact ⟨_,rfl,by simp [clamp,score_next,add_assoc]⟩

theorem total_height (hs : Steps n d) (a : ℤ) (N : ℕ) (m : ℕ → ℕ) (hk : k ≤ n) :
    score d (batch N (clamp a N d m)).2.2 k = (clamp a N d m k : ℤ)-clamp a N d m 0 := by
  rw [position (fun j _ => ceiling a N d m j) (legal hs a m) hk]

end VASS.Ordinary.Raw.Reward.Layers.Peel
