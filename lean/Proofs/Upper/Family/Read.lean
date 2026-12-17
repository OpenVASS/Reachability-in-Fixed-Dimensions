import Proofs.Upper.Family.Attach
import Proofs.Upper.Visits.Pack

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable [DecidableEq I] [Fintype I] {y : (j : I) → Bodies d s c j → ℝ}

theorem read_exterior (j : J) :
    evaluate ((F.attach S i).L (.inl j)) (joint w y) = evaluate (F.L j) w :=
  eval_common _ _ _

theorem read_local (k : ↥S) (j : Equations Empty d (s k.val)) :
    evaluate ((F.attach S i).L (.inr ⟨k,j⟩)) (joint w y) =
      evaluate ((F.part k.val).equations j) (Sum.elim w (y k.val)) :=
  eval_local (Y := Bodies d s c) k.val _ _ _

theorem read_mark (t : T) :
    evaluate ((F.attach S i).O (.inl t)) (joint w y) = evaluate (F.mark t) w :=
  eval_common _ _ _

theorem read_side (t : U i) :
    evaluate ((F.attach S i).O (.inr (.inl t))) (joint w y) =
      evaluate ((F.part i).O t) w :=
  eval_common _ _ _

theorem read_test (k : ↥S)
    (t : Outputs (U k.val) (F.part k.val).active (s k.val) (c k.val)) :
    evaluate ((F.attach S i).O (.inr (.inr ⟨k,t⟩))) (joint w y) =
      evaluate ((F.part k.val).outputs t) (Sum.elim w (y k.val)) :=
  eval_local (Y := Bodies d s c) k.val _ _ _

theorem read_left :
    project (F.attach S i).left (joint w y) = project (F.part i).left w :=
  funext fun _ => eval_common _ _ _

theorem read_right :
    project (F.attach S i).right (joint w y) = project (F.part i).right w :=
  funext fun _ => eval_common _ _ _

omit [Fintype X] [DecidableEq I] [Fintype I] in
theorem joint_nonneg (hw : ∀ x, 0 ≤ w x) (hy : ∀ j p, 0 ≤ y j p) :
    ∀ q, 0 ≤ joint w y q := by
  rintro (x | ⟨j,p⟩)
  · exact hw x
  · exact hy j p

end VASS.Linear.Ordered.Family
