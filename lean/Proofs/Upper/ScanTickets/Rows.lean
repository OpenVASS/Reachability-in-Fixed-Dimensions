import Proofs.Upper.ScanTickets.Plan

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

variable {M c n L : ℕ} {A : Slice d} {k : Segment d} {g : Row d}
  {s : List (Slice d)} {t : List (Segment d)} {b : Row d}

namespace Slice

variable {B : A.Bookings}

theorem read_at (j : A.Stops) (i : Fin d) (m : Vars B → ℕ) :
    read (mat B D j i) m = (B j).pool.move (m ∘ loc B j) D i := by
  rw [row_eq,Assembly.gather_read]
  simp only [Linear.read,entry,Pool.move,mul_sum,mul_assoc]
  exact sum_congr rfl fun _ _ => by ring

theorem booked (hv : A.Valid B G H M S Q T) (m : Vars B → ℕ) :
    A.part.Ticketed G m H S Q T D ((segment B D g).atCount m 0).moves := by
  intro j hj
  let i : A.Stops := ⟨j,List.mem_toFinset.mpr hj⟩
  exact ⟨A.site j,(B i).n,(B i).pool,(B i).price,(B i).L,loc B i,hv.sub i,hv.pc i,
    hv.waiting i,inj B i,hv.ticket i,funext fun a => read_at i a m,hv.check i⟩

theorem sum_at (j : A.Stops) (i : Fin d) (y : Vars B → ℝ) :
    evaluate (mat B D j i) y =
      ∑ t, ((D : ℝ)*y (loc B j t)) * ((B j).pool.column t i : ℝ) := by
  rw [row_eq,Assembly.gather_eval]
  simp only [entry,evaluate,Function.comp_apply,Int.cast_mul,Int.cast_natCast]
  exact sum_congr rfl fun _ _ => by ring

theorem old_at (hv : A.Valid B G H M S Q T) (hd : 0 < D) (j : A.Stops) (i : Fin d) :
    evaluate (mat B D j i) (wage B D) = (A.site j).move i := by
  rw [sum_at,← hv.plan j,sum_apply]
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [wage,loc,liftRow,mul_div_cancel₀ _ hn]

theorem old_steps (hv : A.Valid B G H M S Q T) (hd : 0 < D) {v : List (Check d)}
    (e : v ⊆ A.part.stops) (i : Fin d) :
    evaluate ((segment B D g).stepSum v i) (wage B D) = A.sumBefore v i := by
  induction v with
  | nil => simp [Segment.stepSum,evaluate,sumBefore]
  | cons j v ih =>
    let a : A.Stops := ⟨j,List.mem_toFinset.mpr (e (by simp))⟩
    change evaluate (mat B D a i + (show Vars B → ℤ from (segment B D g).stepSum v i)) (wage B D) = _
    rw [Assembly.plus,old_at hv hd a,ih (fun _ ht => e (by simp [ht]))]
    simp [sumBefore,a]

theorem one_span (hv : A.Valid B G H M S Q T) (hc : CoversClosed G V) (j : A.Stops)
    (y : Vars B → ℝ) :
    Visits.project (mat B D j) y ∈ V := by
  have he : Visits.project (mat B D j) y =
      ∑ t, ((D : ℝ)*y (loc B j t)) • liftRow ((B j).pool.column t) := by
    ext i
    simp [Visits.project,sum_at,liftRow]
  rw [he]
  apply Submodule.sum_mem
  intro t _
  obtain ⟨w,hw,ht⟩ := (hv.ticket j).block t
  rw [← ht]
  exact V.smul_mem _ (hc.balanced (hw.sub.trans (hv.sub j)) hw.balanced)

theorem in_span (hv : A.Valid B G H M S Q T) (hc : CoversClosed G V)
    {v : List (Check d)} (e : v ⊆ A.part.stops) (y : Vars B → ℝ) :
    Visits.project ((segment B D g).stepSum v) y ∈ V := by
  induction v with
  | nil =>
    rw [show Visits.project ((segment B D g).stepSum []) y = 0 by
      ext;simp [Visits.project,evaluate,Segment.stepSum]]
    exact V.zero_mem
  | cons j v ih =>
    let a : A.Stops := ⟨j,List.mem_toFinset.mpr (e (by simp))⟩
    have he : Visits.project ((segment B D g).stepSum (j::v)) y =
        Visits.project (mat B D a) y + Visits.project ((segment B D g).stepSum v) y :=
      funext fun i => Assembly.plus _ _ _
    rw [he]
    exact V.add_mem (one_span hv hc a y) (ih (fun _ ht => e (by simp [ht])))

end Slice
end
end VASS.Ordinary.Raw.Terminal
