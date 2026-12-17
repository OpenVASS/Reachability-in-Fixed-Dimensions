import Statements.Gains
import Proofs.Upper.Box.Capacity

/-! A gain cannot have a blocking price. Restricting the price to
the requested coordinates commutes with evaluation on effects. -/

namespace VASS.Ordinary

variable {d : ℕ} {S : Finset (Fin d)} {rev : Bool} {G : List (Arc d)}

@[simp] theorem oriented_add (r : Bool) (a b : ℤ) :
    oriented r (a+b) = oriented r a + oriented r b := by
  cases r <;> simp [oriented,add_comm]

@[simp] theorem oriented_zero (r : Bool) : oriented r 0 = 0 := by cases r <;> simp [oriented]

theorem opposite_cost (rev : Bool) (w : List (Arc d)) (f : Fin d → ℕ) :
    cost (signed (!rev) f) w = -Linear.read (cycleRow rev w) f := by
  rw [cycleRow_read]
  cases rev <;> simp [cost,pairing,signed,Finset.sum_neg_distrib]

theorem Gaining.excludes {cs : List (List (Arc d))} (h : Gaining G rev S cs) :
    ¬ ∃ f, Blocks G rev S f := by
  rintro ⟨f,⟨i,hi⟩,hs,hb⟩
  have hp := hb.list cs h.1
  rw [opposite_cost] at hp
  have hm : i ∈ S := Classical.byContradiction fun e => hi.ne' (hs i e)
  apply (neg_nonneg.mp hp).not_gt
  apply Finset.sum_pos'
  · intro j _
    by_cases he : j ∈ S
    · exact mul_nonneg (h.2 j he).le (Int.natCast_nonneg _)
    · simp [hs j he]
  · exact ⟨i,Finset.mem_univ _,mul_pos (h.2 i hm) (by exact_mod_cast hi)⟩

def onSet (S : Finset (Fin d)) (y : S → ℕ) (i : Fin d) :=
  if h : i ∈ S then y ⟨i,h⟩ else 0

theorem onSet_read (a : Row d) (S : Finset (Fin d)) (y : S → ℕ) :
    Linear.read a (onSet S y) = Linear.read (fun j : S => a j) y := by
  have he := Finset.sum_subtype (F := inferInstanceAs (Fintype ↥S)) S (p := fun i => i ∈ S) (fun _ => Iff.rfl)
    (fun i => a i * (onSet S y i : ℤ))
  have hs : Linear.read a (onSet S y) = ∑ i ∈ S, a i * (onSet S y i : ℤ) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    simp [onSet,hj]
  rw [hs,he]
  simp [Linear.read,onSet]

theorem onSet_bounded {y : S → ℕ} {M : ℕ} (hy : Linear.Bounded M y) :
    Linear.Bounded M (onSet S y) := by
  intro i
  unfold onSet
  split
  · exact hy _
  · exact Nat.zero_le _

end VASS.Ordinary
