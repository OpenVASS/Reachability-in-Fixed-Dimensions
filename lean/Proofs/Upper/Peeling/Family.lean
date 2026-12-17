import Proofs.Upper.Peeling.Count
import Proofs.Upper.Peeling.Vertical

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet} {a b : ℤ}

def family (n N : ℕ) (d : ℕ → ℤ) (m z : ℕ → ℕ) :
    Fin N ⊕ Losses n d m → Packet := Sum.elim (fun i => horizontal (level z i)) loss

def cut (n N : ℕ) (d : ℕ → ℤ) (m z : ℕ → ℕ) :=
  ∑ i, family n N d m z i

theorem correct (hs : Steps n d) (hg : ∀ j < n, (g j).natAbs ≤ L)
    (hv : ∀ j < n, d j = 0 → g j ≤ 0) (hz : z = clamp a N d m)
    (i : Fin N ⊕ Losses n d m) : Profile n d g L (family n N d m z i) := by
  subst z
  cases i with
  | inl i => exact .inl ⟨_,legal hs a m i,rfl⟩
  | inr i => exact loss_ok hg hv i

theorem cut_eq :
    cut n N d m z = batch N z + vertical n d m := by
  rw [cut,Fintype.sum_sum_type];rfl

theorem starting (n : ℕ) (d : ℕ → ℤ) (m : ℕ → ℕ) (hz : z 0 ≤ N) :
    (cut n N d m z).1 = z 0 ∧ (cut n N d m z).2.1 = N-z 0 := by
  simp only [cut_eq,Prod.fst_add,Prod.snd_add,batch_first hz,batch_second hz,
    (vertical_zero n d m).1,(vertical_zero n d m).2,add_zero,and_self]

theorem erased (hk : k ≤ n) : score d (vertical n d m).2.2 k = 0 := by
  apply sum_eq_zero
  intro j hj
  rw [vertical_count ((mem_range.mp hj).trans_le hk),copies]
  split <;> simp_all

theorem counts (hs : Steps n d) (hz : z = clamp a N d m) (hk : k < n) :
    (cut n N d m z).2.2 k ≤ m k ∧
      (d k = 0 → (cut n N d m z).2.2 k = m k) := by
  subst z
  obtain ⟨h₁,h₂⟩ := cover hs a N m hk
  rw [cut_eq,Prod.snd_add,Prod.snd_add,Pi.add_apply,vertical_count hk,copies]
  by_cases he : d k = 0
  · simp [he,h₂ he]
  · simp [he,h₁]

theorem height (hs : Steps n d) (hz : z = clamp a N d m) (hk : k ≤ n) :
    score d (cut n N d m z).2.2 k = (z k : ℤ) - z 0 := by
  subst z
  rw [cut_eq,Prod.snd_add,Prod.snd_add,score_add,erased hk,add_zero,total_height hs _ _ _ hk]

end VASS.Ordinary.Raw.Reward.Layers.Peel
