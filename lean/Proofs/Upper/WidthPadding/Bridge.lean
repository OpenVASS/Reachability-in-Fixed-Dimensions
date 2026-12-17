import Statements.Eight
import Statements.MixedSix
import Proofs.Upper.Accounting.Uniform
import Proofs.Upper.Uniform

/-! Zero coordinates transfer length bounds to smaller widths.
The running time uses the same padded cutoff for every input,
including the width-zero instance of binary size two. -/

namespace VASS.Ordinary.WidthPadding

open Budget

def index (d : ℕ) := max 3 (ceilingIndex d)

private theorem below_width {w k : ℕ}
    (h : ∃ c, ∀ A : Instance w, Reachable A → Short A (cutoff k c A.size)) :
    WitnessBound (fun d _ => d ≤ w) (fun _ => k) := by
  obtain ⟨c, hc⟩ := h
  have pad (r : ℕ) : ∀ {d} (A : Instance d), d+r = w → Reachable A →
      Short A (cutoff k (c+4*r) A.size) := by
    induction r with
    | zero =>
      intro d A hd hr
      simp only [Nat.add_zero] at hd
      subst d
      simpa using hc A hr
    | succ r ih =>
      intro d A hd hr
      have hrun := ih A.extend (by omega) (A.extend_reachable.mpr hr)
      have hsize : A.extend.size ≤ 3*A.size+3 := by
        rw [A.size_extend]
        have := A.count_le
        omega
      have hpad : elementary (c+4*r) A.extend.size ≤ elementary (c+4*(r+1)) A.size := by
        simpa only [Nat.mul_succ, Nat.add_assoc] using elementary_pad hsize (c+4*r)
      exact (A.extend_short _).mp (hrun.mono (F_mono _ hpad))
  refine ⟨c+4*w, fun d A hd hr => ?_⟩
  have hrun := pad (w-d) A (by omega) hr
  exact hrun.mono (F_mono _ (elementary_index (by omega) _))

private theorem search {P : ∀ d, Instance d → Prop} (h : WitnessBound P index) :
    SearchBound P index := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, hb⟩ := budget_uniform c
  let bound := max b (budget c 3 2)
  refine ⟨c, bound, ?_⟩
  intro d A hp
  have hw := A.width_le
  have hcost : budget c (index d) A.size ≤ cutoff (index d) bound A.size := by
    by_cases hsize : 3 ≤ A.size
    · have hk : index d ≤ A.size := by unfold index ceilingIndex; omega
      exact (hb _ _ (Nat.le_trans (by decide : 2 ≤ 3) (le_max_left _ _)) hk).trans
        (F_mono _ (elementary_index (le_max_left _ _) _))
    · have ht : 2 ≤ A.size := by unfold Instance.size Config.size; omega
      have htwo : A.size = 2 := by omega
      have hindex : index d = 3 := by unfold index ceilingIndex; omega
      rw [htwo, hindex]
      exact (le_max_right _ _).trans ((Nat.le_add_left _ _).trans (cutoff_ge ..))
  refine ⟨(A.decide_iff _ _).trans ⟨Short.reachable, hc d A hp⟩, ?_⟩
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _) hcost

theorem all_witness (even : EvenBound) : WitnessBound (fun _ _ => True) index := by
  have low : ∃ c, ∀ A : Instance 6, Reachable A → Short A (cutoff 3 c A.size) := by
    obtain ⟨c, hc⟩ := even
    exact ⟨c, fun A hr => hc 6 A ⟨by decide, by decide⟩ hr⟩
  obtain ⟨a, ha⟩ := below_width low
  obtain ⟨b, hb⟩ := even.ceiling
  refine ⟨max a b, ?_⟩
  intro d A _ hr
  by_cases hd : d ≤ 6
  · rw [show index d = 3 by unfold index ceilingIndex; omega]
    exact (ha d A hd hr).mono (F_mono _ (elementary_index (le_max_left _ _) _))
  rw [show index d = ceilingIndex d by unfold index ceilingIndex; omega]
  exact (hb d A (by unfold allCases; omega) hr).mono
    (F_mono _ (elementary_index (le_max_right _ _) _))

theorem all_widths (even : EvenBound) :
    WitnessBound (fun _ _ => True) index ∧ SearchBound (fun _ _ => True) index :=
  ⟨all_witness even, search (all_witness even)⟩

theorem through_eight_from (six : WitnessBound fiveOrSix ceilingIndex)
    (eight : WitnessBound eightCase floorIndex) :
    WitnessBound (fun d _ => d ≤ 8) index ∧ SearchBound (fun d _ => d ≤ 8) index := by
  have low : ∃ c, ∀ A : Instance 6, Reachable A → Short A (cutoff 3 c A.size) := by
    obtain ⟨c, hc⟩ := six
    exact ⟨c, fun A hr => hc 6 A ⟨by decide, by decide⟩ hr⟩
  have high : ∃ c, ∀ A : Instance 8, Reachable A → Short A (cutoff 4 c A.size) := by
    obtain ⟨c, hc⟩ := eight
    exact ⟨c, fun A hr => hc 8 A rfl hr⟩
  obtain ⟨a, ha⟩ := below_width low
  obtain ⟨b, hb⟩ := below_width high
  have witness : WitnessBound (fun d _ => d ≤ 8) index := by
    refine ⟨max a b, ?_⟩
    intro d A hd hr
    by_cases hlow : d ≤ 6
    · rw [show index d = 3 by unfold index ceilingIndex; omega]
      exact (ha d A hlow hr).mono (F_mono _ (elementary_index (le_max_left _ _) _))
    rw [show index d = 4 by unfold index ceilingIndex; omega]
    exact (hb d A hd hr).mono (F_mono _ (elementary_index (le_max_right _ _) _))
  exact ⟨witness, search witness⟩

end VASS.Ordinary.WidthPadding
