import Proofs.Upper.RankPass.Project
import Proofs.Upper.RankPass.Induction

/-! From simultaneous scans to uniform witness and search bounds.
The six-counter case supplies the first top level. Larger even
widths use the same constants in every pair of ranks. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem even_of_scans (h : PairedScans) : EvenBound := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,c,hc⟩ := close_top a
  obtain ⟨g,hg⟩ := six_chain
  apply from_chains (g+c) t
  intro d A hd
  refine ⟨d,width_cap A,?_⟩
  intro L s hs _
  unfold evenCase at hd
  by_cases he : d = 6
  · rw [show floorIndex d = 3 by unfold floorIndex; omega]
    have h₀ : s.Closed (cutoff 3 g (max L 0)) := by
      rw [max_eq_left (Nat.zero_le _)]
      exact hg s he hs
    exact resize (Nat.le_add_right ..) (Nat.zero_le _) h₀
  let m := d/2-1
  have hm : 3 ≤ m := by unfold m; omega
  have eq : d = 2*m+2 := by unfold m; omega
  have goal := hc id m hm le_rfl (fun _ _ _ => le_rfl)
    (fun i hi _ => (ha i hi).1) (ha m hm).2 eq hs
  rw [show floorIndex d = m+1 by unfold floorIndex m; omega]
  exact resize (Nat.le_add_left ..) le_rfl goal

theorem paired_conclusion : PairedConclusion := by
  intro h
  have even := even_of_scans h
  exact ⟨even,even.search,even.ceiling,even.general_search⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
