import Statements.OddFrontier
import Proofs.Upper.EvenSlot.Slot
import Proofs.Upper.Farkas.Odd
import Proofs.Upper.RankSchedule.Base
import Proofs.Upper.SplitVisit.Support

/-! Transfer the graph bounds to witnesses supported on a smaller
edge list. The search runs on the original graph with its original size. -/

namespace VASS.Ordinary.OddFrontier

open Budget (elementary_index)

private theorem graphSum_le {d : ℕ} {G H : List (Arc d)} (h : G.Sublist H) :
    (G.map Arc.size).sum ≤ (H.map Arc.size).sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons₂ _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem size_le {d : ℕ} (A : Instance d) {G : List (Arc d)} (h : G.Sublist A.graph) :
    ({ A with graph := G } : Instance d).size ≤ A.size := by
  have hLength := h.length_le
  have hSum := graphSum_le h
  unfold Instance.size
  dsimp only
  omega

theorem rankParameter_iff (d m : ℕ) :
    2*m-2 ≤ floorIndex d ↔ m ≤ rankParameter d := by
  unfold rankParameter
  omega

theorem ranked_witness : WitnessBound rankTest floorIndex := by
  obtain ⟨a,ha⟩ := lower_ranks_bound.1
  obtain ⟨b,hb⟩ := odd_cap_witness
  obtain ⟨c,hc⟩ := even_slot_witness
  refine ⟨a+b+c,?_⟩
  intro d A h hr
  have h₁ : a ≤ a+b+c := by omega
  have h₂ : b ≤ a+b+c := by omega
  have h₃ : c ≤ a+b+c := by omega
  rcases h with h | ⟨hd, h | h⟩
  · exact (ha d A h hr).mono (F_mono _ (elementary_index h₁ _))
  · have hm : 3 ≤ rankParameter d := by unfold rankParameter floorIndex; omega
    have hk : 2 * rankParameter d - 2 ≤ floorIndex d := by unfold rankParameter; omega
    exact (hb A _ hm h hr).mono
      ((F_index hk _).trans (F_mono _ (elementary_index h₂ _)))
  · have hm : 3 ≤ rankParameter d := by unfold rankParameter floorIndex; omega
    have hk : 2 * rankParameter d - 2 ≤ floorIndex d := by unfold rankParameter; omega
    exact (hc A _ hm h hr).mono
      ((F_index hk _).trans (F_mono _ (elementary_index h₃ _)))

theorem ranked_search : SearchBound rankTest floorIndex := by
  apply WitnessBound.search ranked_witness
  intro d A h
  have hd : 6 ≤ d := by
    rcases h with hl | ⟨hl,_⟩
    · exact hl.1
    · omega
  have := A.width_le
  unfold floorIndex
  omega

theorem supported_witness : WitnessBound supported floorIndex := by
  obtain ⟨c,hc⟩ := ranked_witness
  refine ⟨c,?_⟩
  rintro d A ⟨_,h⟩ hr
  obtain ⟨G,hG,hRank,hReach⟩ := h hr
  obtain ⟨w,hw,hLen⟩ := hc d { A with graph := G } hRank hReach
  exact ⟨w, hw.mono hG.subset,
    hLen.trans (F_mono _ (elementary_mono c (size_le A hG)))⟩

private theorem valid_index {d : ℕ} (A : Instance d) (h : odd d A) :
    3 ≤ floorIndex d ∧ floorIndex d ≤ A.size := by
  have := A.width_le
  unfold odd at h
  unfold floorIndex
  omega

theorem supported_search : SearchBound supported floorIndex :=
  supported_witness.search fun _ A h => valid_index A h.1

theorem cap_rankTest {d : ℕ} (A : Instance d) (h : odd d A)
    (hCap : ComponentCap A.graph (componentThreshold d)) : rankTest d A := by
  unfold componentThreshold at hCap
  split at hCap
  · exact .inr ⟨by assumption,.inl hCap⟩
  · exact .inl ⟨by have := h.1; omega,.inl hCap⟩

/-- The unresolved cases require a high-rank strongly connected
subgraph in the support of every accepting traversal. -/
theorem high_support {d : ℕ} {A : Instance d} (h : remaining d A)
    {w : List (Arc d)} (hw : Run A.graph A.source w A.target) :
    ∃ H : List (Arc d), ∃ x y : Config d, H ⊆ w ∧ H ⊆ A.graph ∧
      (Instance.mk x y H).stronglyConnected ∧ componentThreshold d < cycleRank H := by
  classical
  let G := usedGraph A w
  have hSub : G.Sublist A.graph := List.filter_sublist
  have hRun : Reachable { A with graph := G } := by
    refine ⟨w,hw.restrict ?_⟩
    intro a ha
    exact List.mem_filter.mpr ⟨hw.subset ha,decide_eq_true ha⟩
  have hCap : ¬ ComponentCap G (componentThreshold d) := fun hCap =>
    h.2 ⟨G,hSub,cap_rankTest { A with graph := G } h.1 hCap,hRun⟩
  unfold ComponentCap at hCap
  push_neg at hCap
  obtain ⟨H,x,y,hHG,hSC,hRank⟩ := hCap
  refine ⟨H,x,y,?_,?_,hSC,hRank⟩
  · intro a ha
    exact of_decide_eq_true (List.mem_filter.mp (hHG ha)).2
  · exact fun a ha => hSub.subset (hHG ha)

/-- Exactly the odd-width cases with no accepting traversal on a ranked
subgraph are still needed for the unrestricted odd-width estimate. -/
theorem witness_iff_remaining :
    WitnessBound odd floorIndex ↔ WitnessBound remaining floorIndex := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun d A h => hc d A h.1⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := supported_witness
    refine ⟨a+b,?_⟩
    intro d A hd hr
    classical
    by_cases h : hasRankedRun A
    · exact (ha d A ⟨hd,fun _ => h⟩ hr).mono
        (F_mono _ (elementary_index (Nat.le_add_right a b) _))
    · exact (hb d A ⟨hd,h⟩ hr).mono
        (F_mono _ (elementary_index (Nat.le_add_left b a) _))

theorem search_from_remaining (h : WitnessBound remaining floorIndex) :
    SearchBound odd floorIndex :=
  (witness_iff_remaining.mpr h).search fun _ A hd => valid_index A hd

theorem full_witness_iff : WitnessBound all floorIndex ↔
    EvenBound ∧ WitnessBound remaining floorIndex := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨⟨c,fun d A h => hc d A h.1⟩,⟨c,fun d A h => hc d A ?_⟩⟩
    exact Nat.le_trans (by decide : 6 ≤ 7) h.1.1
  · rintro ⟨⟨a,ha⟩,hRem⟩
    obtain ⟨b,hb⟩ := witness_iff_remaining.mpr hRem
    refine ⟨a+b,?_⟩
    intro d A hd hr
    by_cases h : d % 2 = 0
    · exact (ha d A ⟨hd,h⟩ hr).mono
        (F_mono _ (elementary_index (Nat.le_add_right a b) _))
    · have hOdd : odd d A := by unfold odd all at *; omega
      exact (hb d A hOdd hr).mono
        (F_mono _ (elementary_index (Nat.le_add_left b a) _))

theorem full_search_from (hEven : EvenBound) (hRem : WitnessBound remaining floorIndex) :
    SearchBound all floorIndex := by
  apply WitnessBound.search (full_witness_iff.mpr ⟨hEven,hRem⟩)
  intro d A hd
  have := A.width_le
  unfold all at hd
  unfold floorIndex
  omega

theorem full_witness_iff_remaining :
    WitnessBound all floorIndex ↔ WitnessBound remaining floorIndex := by
  constructor
  · exact fun h => (full_witness_iff.mp h).2
  · intro h
    obtain ⟨c,hc⟩ := witness_iff_remaining.mpr h
    have priced : HyperplaneBound := ⟨c,fun d A hA => hc d A ⟨hA.1,hA.2.1⟩⟩
    exact full_witness_iff.mpr ⟨priced.even,h⟩

theorem full_search_from_remaining (h : WitnessBound remaining floorIndex) :
    SearchBound all floorIndex :=
  full_search_from (full_witness_iff.mp (full_witness_iff_remaining.mpr h)).1 h

end VASS.Ordinary.OddFrontier
