import Proofs.Upper.Peeling.Level
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j a b p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet}

def copies (d : ℕ → ℤ) (m : ℕ → ℕ) (k : ℕ) := if d k = 0 then m k else 0

abbrev Losses (n : ℕ) (d : ℕ → ℤ) (m : ℕ → ℕ) := Σ j : Fin n, Fin (copies d m j)

def single (t : ℕ) : Packet := (0,0,fun k => if k = t then 1 else 0)

def loss (i : Losses n d m) : Packet := single i.1

def vertical (n : ℕ) (d : ℕ → ℤ) (m : ℕ → ℕ) : Packet := ∑ i : Losses n d m, loss i

theorem single_score (t : ℕ) :
    score g (single t).2.2 k = if t < k then g t else 0 := by
  simp [score,single,ite_mul]

theorem loss_ok (hg : ∀ j < n, (g j).natAbs ≤ L)
    (hv : ∀ j < n, d j = 0 → g j ≤ 0) (i : Losses n d m) :
    Profile n d g L (loss i) := by
  have hj := i.2.isLt
  unfold copies at hj
  have he : d i.1 = 0 := by split at hj <;> omega
  have h := hv i.1 i.1.isLt he
  have := hg _ i.1.isLt
  right
  rw [loss,single_score,if_pos i.1.isLt]
  refine ⟨?_,⟨by simp [load,single],?_⟩,rfl,by omega,h⟩
  · intro j _
    rw [single_score,he]
    simp [single]
  · intro j _
    change (if j = _ then 1 else 0) ≤ 1
    split <;> decide

theorem vertical_zero (n d m) :
    (vertical n d m).1 = 0 ∧ (vertical n d m).2.1 = 0 := by
  simp [vertical,Prod.fst_sum,Prod.snd_sum,loss,single]

theorem vertical_count (hk : k < n) :
    (vertical n d m).2.2 k = copies d m k := by
  rw [vertical,Prod.snd_sum,Prod.snd_sum,sum_apply,Fintype.sum_sigma]
  let t : Fin n := ⟨k,hk⟩
  have eq (i : Fin n) : (k = i.val) = (i = t) := propext ⟨fun h => Fin.ext h.symm,
    fun h => by rw [h]⟩
  simp [loss,single,eq,t]

end VASS.Ordinary.Raw.Reward.Layers.Peel
