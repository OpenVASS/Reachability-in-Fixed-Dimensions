import Proofs.Upper.Nominal.Clip
import Proofs.Upper.Dual.Bound
import Mathlib.Tactic.Ring

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

theorem Nominal.transfer (h : F.Nominal w n z R E) {N : ℕ} {Q : ℝ}
    {rows : Fin (s i) → Fin d → ℤ}
    (hp : Report ((F.part i).interval (n i) (clip (z i))) rows N Q) :
    Report ((F.part i).interval (n i) (z i)) rows N (Q + (d*N : ℕ)*E i) := by
  have hle : Q ≤ Q + (d*N : ℕ)*E i :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (h.errors i))
  refine ⟨hp.bound,hp.active,hp.cycles,hp.ordered,?_,
    fun k => ⟨(hp.load k).1,(hp.load k).2.trans hle⟩,?_⟩
  · intro k
    have hd : |evaluate (rows k) (z i k.castSucc - clip (z i) k.castSucc)| ≤ (d*N : ℕ)*E i := by
      simpa only [Fintype.card_fin,evaluate] using abs_price_sum (hp.bound k)
        (p := z i k.castSucc - clip (z i) k.castSucc) (h.delta i k.castSucc)
    rw [evaluate_sub] at hd
    change |evaluate (rows k) (z i k.castSucc)| ≤ _
    rw [← sub_add_cancel (evaluate (rows k) (z i k.castSucc))
      (evaluate (rows k) (clip (z i) k.castSucc)),add_comm (_ - _)]
    exact (abs_add_le _ _).trans (add_le_add (hp.entry k) hd)
  · intro k l hkl
    have h₀ : l.castSucc ≠ 0 := by
      apply Fin.ne_of_val_ne;simp only [Fin.val_castSucc,Fin.val_zero];unfold Next at hkl;omega
    have hch := hp.change k l hkl
    change 0 ≤ evaluate (rows l - rows k) (clip (z i) l.castSucc) ∧
      evaluate (rows l - rows k) (clip (z i) l.castSucc) ≤ Q at hch
    rw [h.fixed i _ h₀ (Fin.castSucc_ne_last l)] at hch
    exact ⟨hch.1,hch.2.trans hle⟩

theorem reading_factor (d s D M : ℕ) (R : ℝ) :
    priceReading D D (dualSize D D D M) R (allowance d s M R) =
      (readingFactor d s D M : ℝ)*R := by
  simp only [priceReading,cutSize,allowance,driftBound,readingFactor,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one]
  ring

end VASS.Linear.Ordered.Family
