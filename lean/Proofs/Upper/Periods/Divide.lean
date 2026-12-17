import Proofs.Upper.Periods.Insert

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}
variable {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem multiply_aligned (h : Linear.Aligned f z₁) (he : ∀ i, z₂ i = (m : ℤ)*z₁ i) :
    Linear.Aligned f z₂ := by
  intro i
  rw [he]
  exact ⟨fun hi => mul_nonneg (Int.natCast_nonneg _) ((h i).1 hi),
    fun hi => mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) ((h i).2 hi)⟩

def batchCost (B : ℕ) := B*B*B + B*B + (B+1)

theorem Schedule.divide (h : Schedule G f p a q w k) (hl : G.length ≤ B)
    (hc : Batch G a B cs) (hm : Multiple G a q B cs)
    (ha : Linear.Aligned f (effect cs.flatten)) (N : ℕ) :
    ∃ v b, Schedule G f p a q v b ∧ b ≤ k+batchCost B ∧
      ∀ i, effect v i = effect w i + (N : ℤ)*effect cs.flatten i := by
  obtain ⟨m,c,h₁,h₂,hr,h₃,he⟩ := hm
  obtain ⟨u,hu,hq⟩ := h.insert (n := N/m) hr (.inr (multiply_aligned ha he))
  have hs : Usable G a (repeatList cs (N%m)) :=
    Usable.mono hc.2 (repeatList.subset ..)
  obtain ⟨v,hv,ht⟩ := hu.literals hs
  refine ⟨v,_,hv,?_,?_⟩
  · have hn : (repeatList cs (N%m)).length ≤ B*B := by
      rw [repeatList.length]
      exact Nat.mul_le_mul ((Nat.mod_lt _ h₁).le.trans h₂) hc.1
    have := (hs.length hl).trans (Nat.mul_le_mul_right _ hn)
    unfold batchCost
    omega
  · intro i
    rw [ht,hq,he,repeatList.flatten,effect_copies]
    have heq : ((N%m : ℕ) : ℤ) + (m : ℤ)*((N/m : ℕ) : ℤ) = (N : ℤ) := by
      exact_mod_cast Nat.mod_add_div N m
    calc
      _ = effect w i + (((N%m : ℕ) : ℤ) + (m : ℤ)*((N/m : ℕ) : ℤ))*effect cs.flatten i := by ring
      _ = _ := by rw [heq]

end VASS.Ordinary.Raw.Plane
