import Proofs.Upper.Family.Mark
import Proofs.Upper.Family.Step

/-!
Choose a largest-error interval in the remaining finite set and solve
the smaller problem first. If it succeeds then all older errors are
small enough at this step. If it fails, its report is already valid.
-/

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable [Fintype I] [Fintype J] [Fintype T] [∀ j, Fintype (U j)]

theorem solve_or_prices (hv : F.Valid M) (hu : F.Initialize) (hp : F.Separate w R)
    (h : F.Design w n z R E) (h₀ : F.Solves ∅ (solutionBound (2*F.extent) M))
    (S : Finset I) :
    F.Solves S (solutionBound (2*F.extent) M) ∨ ∃ i ∈ S, F.prices n z R E M i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | he
    · rw [he];exact .inl h₀
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image E he
    rcases ih (S.erase i) (Finset.erase_ssubset hi) with hs | ⟨j,hj,hp'⟩
    · rcases step hv hu hp h hs (Finset.notMem_erase i S)
          (fun j hj => hmax j (Finset.mem_of_mem_erase hj)) with ok | bad
      · rw [Finset.insert_erase hi] at ok;exact .inl ok
      · exact .inr ⟨i,hi,bad⟩
    · exact .inr ⟨j,Finset.mem_of_mem_erase hj,hp'⟩

theorem simultaneous : Simultaneous := by
  intro I X J T U _ _ _ _ _ d s c F M w n z R E hv hu hp h
  rcases exterior_mark hv h with he | ⟨x,hx,hb⟩
  · exact .inl he
  have hsize := F.exterior_size
  have h₀ : F.Solves ∅ (solutionBound (2*F.extent) M) :=
    ⟨x,hx,hb.mono (solution_le (by omega) (by omega) (by omega)),by simp⟩
  right
  rcases solve_or_prices hv hu hp h h₀ Finset.univ with hs | ⟨i,_,hi⟩
  · exact .inl hs
  · exact .inr ⟨i,hi⟩

end VASS.Linear.Ordered.Family
