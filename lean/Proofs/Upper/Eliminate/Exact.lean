import Proofs.Upper.Eliminate.Restore
import Proofs.Upper.Eliminate.Size

/-! The guard does not discard a real traversal. Conversely each run
after deletion restores a real traversal with the same endpoints. -/

namespace VASS.Ordinary.Eliminate

open Store

variable {d B : ℕ} {i : Fin (d+1)} {G : List (Arc (d+1))}
    {x y : Config (d+1)} {A : Instance (d+1)}

theorem guard {w : List (Arc (d+1))} (h : Run (product G (unit i) B) x w y)
    (hx : Valid (unit i) B x) :
    Run ((product G (unit i) B).filter (legal B)) x w y := by
  induction h with
  | nil => exact .nil _
  | @cons x y z a w ha hf _ ih =>
    have hy := hx.step ha hf
    refine .cons (List.mem_filter.mpr ⟨ha,?_⟩) hf (ih hy)
    unfold Valid at hx hy
    unfold legal
    rw [← hf.1,← hf.2.1,hx,hy,read_unit,read_unit]
    simp

theorem delete_short (hx : (Linear.read (unit i) A.source.stock).natAbs ≤ B)
    (hy : (Linear.read (unit i) A.target.stock).natAbs ≤ B) (n : ℕ) :
    Short (remove i B A) n ↔ Short (liftInstance A (unit i) B) n := by
  have h₀ : Valid (unit i) B (liftConfig (unit i) B A.source) := value_pack _ hx
  have h₁ : Valid (unit i) B (liftConfig (unit i) B A.target) := value_pack _ hy
  constructor
  · rintro ⟨w,hw,hl⟩
    obtain ⟨u,hu,he⟩ := restore_run (i := i) (B := B) (G := A.graph) hw
    dsimp only [remove,liftInstance] at hu
    rw [restore_drop h₀,restore_drop h₁] at hu
    exact ⟨u,hu,he.le.trans hl⟩
  · rintro ⟨u,hu,hl⟩
    have hr := guard (G := A.graph) hu h₀
    refine ⟨u.map (dropArc i),hr.map (dropConfig i) (dropArc i) ?_ ?_,
      by simpa using hl⟩
    · exact fun a ha => List.mem_map.mpr ⟨a,ha,rfl⟩
    · exact fun _ _ _ _ hf => ⟨hf.1,hf.2.1,fun j => hf.2.2 (i.succAbove j)⟩

theorem exact_reduction : Exact := by
  intro d A i B hx hy hb H
  have h₀ : (Linear.read (unit i) A.source.stock).natAbs ≤ B := by simpa using hx
  have h₁ : (Linear.read (unit i) A.target.stock).natAbs ≤ B := by simpa using hy
  have hh : ∀ w, Run A.graph A.source w A.target → InBox A.graph (unit i) B A.source w := by
    rintro w hw u v y rfl hu
    simpa using hb u v y hu (hw.cut_unique hu)
  have he (n) : Short H n ↔ Short A n :=
    (delete_short h₀ h₁ n).trans (short_iff h₀ hh n)
  refine ⟨?_,he,(size_le i B A).trans (instance_size A h₀ h₁)⟩
  constructor
  · rintro ⟨w,hw⟩
    exact ((he w.length).mp ⟨w,hw,le_rfl⟩).reachable
  · rintro ⟨w,hw⟩
    exact ((he w.length).mpr ⟨w,hw,le_rfl⟩).reachable

end VASS.Ordinary.Eliminate
