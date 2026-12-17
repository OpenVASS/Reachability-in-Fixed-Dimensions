import Proofs.Upper.VisitSlices.Word
import Proofs.Upper.VisitSlices.Slice
import Proofs.Upper.VisitSlices.Changes
import Proofs.Upper.FreeSelection.Choice

/-! A slice needs neither new letters nor extra visits. Assigning the
sum of each visit preserves all paid coordinates, as every tested prefix
ends at a cut of the given list. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

variable {d P a b c i j k T L : ℕ} {G u v w : List (Arc d)} {C : Chunk d}
  {J : Journey d} {x y : Config d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m : List (Stock d)} {W : Finset (Fin d)}

theorem pooled_word : PooledWord := by
  intro d G C P hr hv hl m hm
  obtain ⟨cs,hcs,hn,hp⟩ := pool_components hr hv hl
  obtain ⟨ds,hds,hd,he,hf⟩ := hp.slice hcs le_rfl (Nat.zero_le _) (Nat.lt_succ_self _) hm
  have hi : ds.length ≤ cs.length := by simpa only [List.length_map] using hf.length_le
  exact ⟨ds,hds,hi.trans hn,he,hd⟩

theorem PoolsAt.slice_on {Ω : Finset (Letter d P)}
    (hp : PoolsAt G C cs) (hv : Visits G C a b cs) (hω : Greedy.Uses Visit.letter Ω cs)
    (ha : a ≤ i) (hi : i ≤ j) (hb : j < b) (hm : OfferedList G C i j m) :
    ∃ ds : List (Visit d P), Visits G C i (j+1) ds ∧ PoolsAt G C ds ∧
      ds.flatMap Visit.moves = m ∧ Greedy.Uses Visit.letter Ω ds ∧ ds.length ≤ cs.length := by
  obtain ⟨ds,hds,hd,he,hf⟩ := hp.slice hv ha hi hb hm
  refine ⟨ds,hds,hd,he,?_,by simpa only [List.length_map] using hf.length_le⟩
  intro D hD
  obtain ⟨E,hE,hq⟩ := List.mem_map.mp (hf.subset (List.mem_map_of_mem hD))
  rw [← hq]
  exact hω E hE

theorem PoolsAt.assigned {Ω : Finset (Letter d P)} {z : Stock d}
    (hp : PoolsAt G C cs) (hv : Visits G C a b cs) (hω : Greedy.Uses Visit.letter Ω cs)
    (ha : a ≤ i) (hi : i ≤ j) (hb : j < b) (hm : OfferedList G C i j m)
    (hx : Ledger.Paid W z m) :
    ∃ ds : List (Visit d P), Visits G C i (j+1) ds ∧ PoolsAt G C ds ∧
      Greedy.Uses Visit.letter Ω ds ∧ ds.length ≤ cs.length ∧ ds.flatMap Visit.moves = m ∧
      let t := ds.map fun D => D.moves.sum
      Ledger.Assigned Visit.letter Letter.generates ds t ∧ Ledger.Preserves m t ∧
        Ledger.Paid W z t := by
  obtain ⟨ds,hds,hd,rfl,hω',hn⟩ := hp.slice_on hv hω ha hi hb hm
  obtain ⟨hc,hg⟩ := hds.coarsens
  refine ⟨ds,hds,hd,hω',hn,rfl,hg,hc.preserves,?_⟩
  intro u hu l hl
  obtain ⟨v,hv',he⟩ := hc.cut hu
  rw [he]
  exact hx _ hv' _ hl

end VASS.Ordinary.Raw.Terminal.Outer
