import Proofs.Upper.Farkas.Solve
import Proofs.Upper.Box.Slacks

/-! Give each equality two orientations. The difference of the two
nonnegative dual weights is the separating integral price. -/

namespace VASS.Linear

namespace Farkas

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {b : I → ℤ}

def both (v : I → ℤ) : I ⊕ I → ℤ := Sum.elim v (fun i => -v i)

def diff (y : I ⊕ I → ℕ) (i : I) : ℤ := (y (.inl i) : ℤ) - y (.inr i)

theorem read_both (b : I → ℤ) (y : I ⊕ I → ℕ) :
    read (both b) y = dot (diff y) b := by
  unfold read dot
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [both,diff,Sum.elim_inl,Sum.elim_inr]
  ring

theorem represent (h : ¬ ∃ f, Separates A b f) : ∃ x m, Represents A b x m := by
  let T := fun j => both (A j)
  have hc (y : I ⊕ I → ℕ) (hy : ∀ j, read (T j) y ≤ 0) : read (both b) y ≤ 0 := by
    rw [read_both]
    exact le_of_not_gt fun he => h ⟨diff y,he,fun j => (read_both (A j) y).symm.le.trans (hy j)⟩
  obtain ⟨x,m,hm,hx⟩ := dominate hc
  refine ⟨x,m,hm,fun i => le_antisymm ?_ (hx (.inl i))⟩
  have he := hx (.inr i)
  simpa [T,both,read,Finset.sum_neg_distrib] using he

theorem balance {x : J → ℕ} {m : ℕ} (h : Represents A b x m) (f : I → ℤ) :
    read (fun j => dot f (A j)) x = m * dot f b := by
  calc
    _ = ∑ i, f i * read (fun j => A j i) x := by
      simp only [read,dot,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      unfold dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [h.2 i]
      ring

end Farkas

theorem farkas_alternative : FarkasAlternative := by
  intro I J _ _ A b
  refine ⟨?_,Farkas.represent⟩
  rintro ⟨x,m,hx⟩ ⟨f,hp,hf⟩
  have he : read (fun j => dot f (A j)) x ≤ 0 := Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonpos_of_nonneg (hf j) (Int.natCast_nonneg _)
  rw [Farkas.balance hx] at he
  exact (mul_pos (by exact_mod_cast hx.1 : (0 : ℤ) < m) hp).not_ge he

end VASS.Linear
