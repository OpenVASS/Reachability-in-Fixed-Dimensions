import Statements.ReadingFloor
import Proofs.Upper.SideFloor.Visits
import Proofs.Upper.SidePayment.Planar

/-! Low readings are needed only at visit boundaries. All movements inside the visits remain available for the floor estimate. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}

theorem boundary_floor : BoundaryFloor := by
  obtain ⟨c,hc⟩ := mass_rank
  refine ⟨c,?_⟩
  intro d P a b L G C H T S x cs A β U B hg hs hv hx hf hp ha us hu hl i hi
  obtain ⟨w,hw,hw'⟩ := hf.positive
  have hm : moves us <+: moves cs := by
    obtain ⟨vs,rfl⟩ := hu
    rw [moves_append]
    exact List.prefix_append _ _
  have he : x+(moves us).sum ∈ U :=
    RankEases.cut_mem hx (silent_visits hg hv) hm
  have hn : ∀ i ∈ T, 0 ≤ (x+(moves us).sum) i := hp _ hm
  exact side_estimate hf.subset hf.rank hw hw'
    (fun D hd h => hc H C.waiting T D _ hs hd he hn h) hn (ha _ hm) hl hi

theorem cap_of_ceiling (hc : Ceiling S x cs α) (ha : 0 ≤ α) :
    MassCap S x cs (d*α) := by
  intro us hu
  apply le_trans (Finset.sum_le_sum (s:=S)
    (fun i hi => hc _ hu i hi))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (by simpa using Finset.card_le_univ S)) ha

theorem room_last (h : RoomAt T S x (us++vs) δ) :
    RoomAt T S (x+(moves us).sum) vs δ := by
  intro w hw i hi
  have h' := h _ ((List.prefix_append_right_inj us).mpr hw) i hi
  simpa only [moves_append,List.sum_append,add_assoc] using h'

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
