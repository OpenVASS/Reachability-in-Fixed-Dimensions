import Proofs.Upper.RankAllowance.Scans

/-! Assign index 2i-3 to the internal call at threshold 2i.
At an even top width 2i+2, one more level handles long graphs. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem odd_cap :
    ∃ c t, ∀ m, 3 ≤ m → Carry (2*m+2) (fun L => cutoff (2*m-2) c (max L t)) := by
  obtain ⟨a,ha⟩ := available_scans
  obtain ⟨t,c,hc⟩ := close_internal a
  refine ⟨c,t,?_⟩
  intro m hm
  rw [show 2*m-2 = 2*m-3+1 by omega]
  apply hc (fun i => 2*i-3) m hm (by decide)
  · intro i hi _
    omega
  intro i hi _
  exact ha false _ _ (by omega) (by omega) (by simp)

theorem even_top :
    ∃ c t, ∀ m, 3 ≤ m → ∀ {d L : ℕ} {s : Chain d},
      d = 2*m+2 → s.Problem L → s.Closed (cutoff (d-3) c (max L t)) := by
  obtain ⟨a,ha⟩ := available_scans
  obtain ⟨t,c,hc⟩ := close_top a
  refine ⟨c,t,?_⟩
  intro m hm d L s eq hs
  rw [show d-3 = 2*m-2+1 by omega]
  refine hc (fun i => 2*i-2) m hm (by decide) ?_ ?_ ?_ eq hs
  all_goals dsimp only
  · intro i hi _
    omega
  · intro i hi _
    exact ha false _ _ (by omega) (by omega) (by simp)
  exact ha true _ _ (by omega) (by omega) (fun _ => by omega)

theorem broad_chains : ∃ c t, ∀ {d L : ℕ} {s : Chain d},
    7 ≤ d → s.Problem L → s.Capped d → s.Closed (cutoff (d-3) c (max L t)) := by
  obtain ⟨a,p,even⟩ := even_top
  obtain ⟨b,q,odd⟩ := odd_cap
  refine ⟨a+b,p+q,?_⟩
  intro d L s hd hs hcap
  by_cases e : d % 2 = 0
  · have h := even (d/2-1) (by omega) (by omega : d = 2*(d/2-1)+2) hs
    exact resize (Nat.le_add_right ..) (Nat.le_add_right ..) h
  have h := carry_closed (odd (d/2) (by omega)) hs (hcap _ (by omega : d < 2*(d/2)+2))
  rw [show d-3 = 2*(d/2)-2 by omega]
  exact resize (Nat.le_add_left ..) (Nat.le_add_left ..) h

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
