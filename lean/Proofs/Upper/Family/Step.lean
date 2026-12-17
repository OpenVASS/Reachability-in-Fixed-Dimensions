import Proofs.Upper.Family.Initialize
import Proofs.Upper.Family.Separate
import Proofs.Upper.Family.Success
import Proofs.Upper.Family.Large
import Proofs.Upper.Visits.Alternative

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable [DecidableEq I] [Fintype I] [Fintype J] [Fintype T] [∀ j, Fintype (U j)]

theorem step (hv : F.Valid M) (hu : F.Initialize) (hp : F.Separate w R)
    (h : F.Design w n z R E) (hs : F.Solves S (solutionBound (2*F.extent) M))
    (hne : i ∉ S) (hi : ∀ j ∈ S, E j ≤ E i) :
    F.Solves (insert i S) (solutionBound (2*F.extent) M) ∨ F.prices n z R E M i := by
  have hd := h.attach hi
  have hc := h.separate hp hne hi
  obtain ⟨ha,hr,ht⟩ := sizes F S i
  rcases visit_alternative (F.attach S i) M _ _ _ (R + E i)
      (hv.attach S i) (hs.init hu hne) hc hd with ⟨v,hv',hb⟩ | ⟨rows,hrows⟩
  · exact .inl (success hv' (hb.mono (solution_le ha hr ht)))
  · have hR := hd.nonneg
    exact .inr ⟨rows,report_large ha hr ht hR
      (hR.trans (le_allowance d (s i) M hR)) hrows⟩

end VASS.Linear.Ordered.Family
