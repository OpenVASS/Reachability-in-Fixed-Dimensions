import Proofs.Upper.Family.Read

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

def bundle {A : Type} (n : (i : I) → Fin (s i) → Fin (c i) → A)
    (z : (i : I) → Fin (s i+1) → Fin d → A) (i : I) : Bodies d s c i → A :=
  Sum.elim (fun p => n i p.1 p.2) (fun p => z i p.1 p.2)

theorem Design.local_approx (h : F.Design w n z R E) (k : I) :
    Approximate (F.part k).equations (F.part k).outputs
      (Sum.elim w (bundle n z k)) (E k) :=
  (h.parts k).approximate

theorem Design.body_nonneg (h : F.Design w n z R E) (k : I) (p : Bodies d s c k) :
    0 ≤ bundle n z k p := (h.local_approx k).1 (.inr p)

theorem Design.le_total (h : F.Design w n z R E) (k : I) : E k ≤ R + E k :=
  le_add_of_nonneg_left h.nonneg

theorem Design.le_sum (h : F.Design w n z R E) (k : I) : R ≤ R + E k :=
  le_add_of_nonneg_right (h.parts k).nonneg

variable [DecidableEq I] [Fintype I] {y : (j : I) → Bodies d s c j → ℝ}

theorem Design.attach (h : F.Design w n z R E) (hi : ∀ j ∈ S, E j ≤ E i) :
    (F.attach S i).Design (joint w (bundle n z)) (n i) (z i) (R + E i) := by
  have hle := h.le_total i
  refine ⟨h.nonneg.trans (h.le_sum i),?_,(h.parts i).counts,(h.parts i).stocks,
    ?_,?_,fun k j => ((h.parts i).balances k j).trans hle⟩
  · refine ⟨joint_nonneg h.inputs h.body_nonneg,?_,?_⟩
    · rintro (j | ⟨k,j⟩)
      · rw [read_exterior];exact (h.equations j).trans (h.le_sum i)
      · rw [read_local]
        exact ((h.local_approx k.val).2.1 j).trans ((hi k.val k.property).trans hle)
    · rintro (t | t | ⟨k,t⟩)
      · rw [read_mark]
        exact (neg_nonpos.mpr (h.nonneg.trans (h.le_sum i))).trans (h.marks t)
      · rw [read_side]
        exact (neg_le_neg hle).trans ((h.parts i).exterior.2.2 t)
      · rw [read_test]
        exact (neg_le_neg ((hi k.val k.property).trans hle)).trans ((h.local_approx k.val).2.2 t)
  · rw [read_left];exact fun j => ((h.parts i).start j).trans hle
  · rw [read_right];exact fun j => ((h.parts i).finish j).trans hle

end VASS.Linear.Ordered.Family
