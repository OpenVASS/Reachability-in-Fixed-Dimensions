import Proofs.Growth
import Proofs.Transfers

namespace VASS

open Action

variable {X : Type} {V : (X → ℕ) → Prop}

/-- Empty the first counter into the second, then double on the return.
Exiting either loop early can only reduce the final sum. -/
def twice : Action Pair := forward.star ;;ₐ (put 2 ⊗ₐ take 1).star

theorem twice_write : Writes V read2 (fun _ => twice) :=
  forward_write.star.seq ((put_fixed 2).tensor take_one).star

theorem twice_iff (a b : Pair) : twice a b ↔
    ∃ i j : ℕ, i ≤ a.1 ∧ j ≤ a.2+i ∧ b.1+i = a.1+2*j ∧ b.2+j = a.2+i := by
  simp only [twice,forward,seq,star_iff,tensor_rep,take_rep,put_rep,Nat.one_mul,tensor,take,put]
  constructor
  · rintro ⟨z,⟨i,hi,hi'⟩,j,hj,hj'⟩
    exact ⟨i,j,by omega,by omega,by omega,by omega⟩
  · rintro ⟨i,j,hi,hj,he,hf⟩
    exact ⟨(a.1-i,a.2+i),⟨i,by dsimp;omega,rfl⟩,j,by dsimp;omega,hf.symm⟩

theorem twice_le {a b : Pair} (h : twice a b) : tot2 b ≤ 2 * tot2 a := by
  obtain ⟨i,j,hi,hj,he,hf⟩ := (twice_iff _ _).mp h
  unfold tot2; omega

theorem twice_full (a : Pair) : twice a (2*tot2 a,0) :=
  (twice_iff _ _).mpr ⟨a.1,tot2 a,le_rfl,by unfold tot2; omega,
    by dsimp [tot2];omega,by dsimp [tot2];omega⟩

theorem twice_rep_le {a b : Pair} {n : ℕ} (h : twice.rep n a b) :
    tot2 b ≤ 2^n * tot2 a := by
  induction n generalizing a with
  | zero => change a = b at h; subst a; simp
  | succ n ih =>
    obtain ⟨c,e,f⟩ := h
    rw [pow_succ,Nat.mul_assoc]
    exact (ih f).trans (Nat.mul_le_mul_left _ (twice_le e))

theorem twice_rep_full (n a : ℕ) : twice.rep n (a,0) (2^n*a,0) := by
  induction n generalizing a with
  | zero => simp [rep]
  | succ n ih =>
    rw [pow_succ,Nat.mul_assoc]
    exact ⟨_,twice_full _,ih _⟩

end VASS
