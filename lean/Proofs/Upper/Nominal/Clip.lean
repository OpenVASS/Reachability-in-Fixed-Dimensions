import Statements.Nominal
import Mathlib.Tactic.Linarith

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

def clip {m : ℕ} (a : Fin (m+1) → Stock d) (k : Fin (m+1)) (j : Fin d) :=
  max 0 (a k j)

theorem Nominal.delta (h : F.Nominal w n z R E) (i : I) (k : Fin (s i + 1)) (j : Fin d) :
    |z i k j - clip (z i) k j| ≤ E i := by
  unfold clip
  rcases le_total (z i k j) 0 with hp | hp
  · rw [max_eq_left hp,sub_zero,abs_of_nonpos hp]
    linarith [h.lower i k j]
  · rw [max_eq_right hp,sub_self,abs_zero];exact h.errors i

theorem Nominal.fixed (h : F.Nominal w n z R E) (i : I) (k : Fin (s i+1))
    (h₀ : k ≠ 0) (h₁ : k ≠ Fin.last (s i)) : clip (z i) k = z i k :=
  funext fun j => max_eq_right (h.internal i k h₀ h₁ j)

theorem Nominal.error (h : F.Nominal w n z R E) (i : I) (k : Fin (s i)) (j : Fin d) :
    |defect (clip (z i)) ((F.part i).gain (n i)) k j| ≤ 3*E i := by
  have ha := abs_le.mp (h.delta i k.castSucc j)
  have hb := abs_le.mp (h.delta i k.succ j)
  have hc := abs_le.mp (h.balances i k j)
  simp only [defect,Pi.add_apply,Pi.sub_apply] at hc ⊢
  rw [abs_le];constructor <;> linarith

theorem Nominal.design (h : F.Nominal w n z R E) :
    F.Design w n (fun i => clip (z i)) R (fun i => 3*E i) := by
  refine ⟨h.nonneg,h.inputs,h.equations,h.marks,fun i => ?_⟩
  have hl : E i ≤ 3*E i := by linarith [h.errors i]
  refine ⟨(h.errors i).trans hl,⟨h.inputs,fun j => Empty.elim j,
      fun t => (neg_le_neg hl).trans (h.sides i t)⟩,h.counts i,fun k j => le_max_left _ _,
    ?_,?_,h.error i⟩
  · intro j;rw [← h.start i];exact (h.delta i 0 j).trans hl
  · intro j;rw [← h.finish i,abs_sub_comm];exact (h.delta i _ j).trans hl

end VASS.Linear.Ordered.Family
