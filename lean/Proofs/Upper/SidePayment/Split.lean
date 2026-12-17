import Proofs.Upper.SidePayment.Fees
import Proofs.Upper.RankEases.Basic

/-! A single visit contributes its residual to one of the two receiving
sections. The other section receives zero from this visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem select_split (hs : OneSign (silentSpace H A.waiting) D S B)
    (hg : cycleSpace G ≤ H) (hr : PhysicalRetention G A P S K)
    (hc : C.Valid G A) (hp : Ledger.Paid S x C.moves)
    (hx : mass S x ≤ α) (hy : mass S (x+C.moves.sum) ≤ α) :
    ∃ q z w, OfferedList G A C.first C.last q ∧
      Split C.letter D S x (sideFee K B*α) C.moves q z w := by
  obtain ⟨q,ho,hb,hm,hcost⟩ := hr C hc x (x+C.moves.sum) hp
    (fun _ hi => hp.finish hi) (fun _ _ => le_rfl)
  have hz : ∀ i ∈ S, (C.moves.sum-q.sum) i ≤ 0 := by
    intro i hi
    rw [Pi.sub_apply]
    exact sub_nonpos.mpr (le_of_add_le_add_left (hm.exit i hi))
  have hw : C.moves.sum-q.sum ∈ silentSpace H A.waiting :=
    Submodule.sub_mem _ (RankEases.sum_mem (silent_offers hg hc.source))
      (RankEases.sum_mem (silent_offers hg ho))
  obtain ⟨hv,hd⟩ := small_residual hx hy hp hz hcost
  obtain ⟨hf,hclass⟩ := split_fee hs hw hd
  have hq : ∀ i, expense q i - q.sum i ≤ 2*(K*α) := by
    intro i
    linarith only [(le_travel (Finset.mem_univ i) q).trans hv,(abs_le.mp (abs_sum q i)).1]
  have he := (travel_nonneg Finset.univ q).trans (hv.trans hf)
  rcases hclass with hearly|hlate
  · refine ⟨q,C.moves.sum-q.sum,0,ho,⟨hb.2.trans (append_zero _),hb.1,Conic.zero _,
      fun i hi => ⟨hz i hi,le_rfl⟩,hm.paid,?_,?_⟩⟩
    · intro i hi
      linarith only [hq i,hearly i hi]
    intro i _
    simp only [Pi.zero_apply,abs_zero,add_zero]
    linarith only [he]
  refine ⟨q,0,C.moves.sum-q.sum,ho,⟨hb.2.trans ((append_zero q).append (.refl _)),
    Conic.zero _,hb.1,fun i hi => ⟨le_rfl,hz i hi⟩,hm.paid,?_,?_⟩⟩
  · intro i _
    simp only [Pi.zero_apply,abs_zero,sub_zero,add_zero]
    linarith only [hq i,hf]
  intro i hi
  linarith only [hlate i hi,(travel_nonneg Finset.univ q).trans hv]

end VASS.Ordinary.Raw.Terminal.Redemption
