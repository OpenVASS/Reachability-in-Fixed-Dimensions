import Statements.MixedDescent
import Proofs.Upper.MixedTree.Edit
import Proofs.Upper.RankSchedule.Descendants

/-! Raising the threshold can only remove marks. At a reported
coordinate it removes at least one, even if other visits change too. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget

variable {d L X N : ℕ} {e : Entry} {j : Job d} {t : Tree d (Job d)}

theorem marks_sub (j : Job d) (b : Bool) (h : L ≤ N) :
    (j.pending N).marks b ⊆ (j.pending L).marks b := by
  intro i hi
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hi
  refine Finset.mem_sdiff.mpr ⟨ha,fun hl => hn ?_⟩
  cases b <;> exact Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp hl).2.trans h⟩

theorem fee_le (e : Entry) (j : Job d) (h : L ≤ N) : fee e N j ≤ fee e L j := by
  have ha := Finset.card_le_card (marks_sub j false h)
  have hb := Finset.card_le_card (marks_sub j true h)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left ha (Pending.reserve d (quota d e.cap) j.tier)) hb) 1

theorem fee_lt (e : Entry) (hl : L ≤ X) (hn : X ≤ N)
    (h : Low j.visit j.active (j.inlet X) (j.outlet X) N) : fee e N j < fee e L j := by
  have hs (b) := marks_sub j b (hl.trans hn)
  have ha := Finset.card_le_card (hs false)
  have hb := Finset.card_le_card (hs true)
  have he : (j.pending N).tier = (j.pending L).tier := rfl
  unfold fee Pending.amount
  rw [he]
  rcases h with ⟨i,hi,hn'⟩ | ⟨i,hi,hn'⟩
  · have hx : (j.pending N).marks false ⊂ (j.pending L).marks false := by
      refine ⟨hs false,fun g => ?_⟩
      have hm := g (marks_sub j false hl (show i ∈ (j.pending X).marks false from hi))
      exact (Finset.mem_sdiff.mp hm).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hn'⟩)
    have := Finset.card_lt_card hx
    omega
  have hx : (j.pending N).marks true ⊂ (j.pending L).marks true := by
    refine ⟨hs true,fun g => ?_⟩
    have hm := g (marks_sub j true hl (show i ∈ (j.pending X).marks true from hi))
    exact (Finset.mem_sdiff.mp hm).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hn'⟩)
  have := Finset.card_lt_card hx
  omega

theorem weight_eq (t : Tree d (Job d)) (e : Entry) (L : ℕ) :
    t.weight (fee e L) = Pending.total (quota d e.cap) (t.items.map (Job.pending L)) := by
  simp only [Tree.weight,Pending.total,List.map_map]
  rfl

theorem count_le (t : Tree d (Job d)) (e : Entry) (L : ℕ) :
    t.items.length ≤ t.weight (fee e L) := by
  have hu : t.weight (fun _ => 1) = t.items.length := by
    simp [Tree.weight]
  rw [← hu]
  exact Tree.weight_le (fun j _ => Nat.succ_le_succ (Nat.zero_le _))

end VASS.Ordinary.Raw.Terminal.Mixed
