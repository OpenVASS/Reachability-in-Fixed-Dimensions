import Statements.ForcedLows
import Proofs.Upper.FLTransfer.Short

/-! Apply FL to a list of offers in its original order. The stock
readings use the number of offers so far. A recorded graph cut
specifies the base of one offer and may occur more than once. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Outer.RankSelection
open Redemption

theorem offered_lows_of_forced_lows (h : FL.ForcedLows) :
    ∃ c, 1 ≤ c ∧ ∀ {d P D m a b : ℕ} (G : List (Arc d)) (A : Chunk d)
      (I : Letter d P) (p : List (Stock d)) (V : Space d)
      (T R : Finset (Fin d)) (x : Stock d) (s : ℝ) (left right : Fin m → ℕ),
      d ≤ D → P ≤ D → OfferedList G A a b p →
      (∀ k, a ≤ k → k ≤ b → ∀ z, OfferedAt G A k z → I.admits z) →
      BoundUpdates G D → Outer.CutGraphs G A D a (b+1) →
      SmallKernel V D → (∀ k, a ≤ k → k ≤ b → ∀ z, OfferedAt G A k z → z ∈ V) →
      R ⊆ T → rankOn V R = rankOn V T → Ledger.Paid T x p → 0 < s →
      (∀ i, left i ≤ right i ∧ right i ≤ p.length) →
      (∀ i j, i < j → ∃ t, right i < t ∧ t < left j ∧ s ≤ mass R (x + (p.take t).sum)) →
      let K := selectionCost c 3 1 D
      K < m → ∃ (i : Fin m) (q : List (Stock d)), q.length = p.length ∧
        OfferedList G A a b q ∧ Budget I p q ∧ Ledger.Paid T x q ∧
        (∀ j ∈ T, q.sum j = p.sum j) ∧
        ∀ t, left i ≤ t → t ≤ right i → s ≤ K * mass R (x + (q.take t).sum) := by
  obtain ⟨c, hc, hlow⟩ := h
  refine ⟨c, hc, ?_⟩
  intro d P D m a b G A I p V T R x s left right hd hP hp hi hu hg hsmall hspace
    hRT hrank hpaid hs hbounds hpeaks K hK
  obtain ⟨n, base, old, hold, hvalid, hreplace, cut, _, hcut⟩ :=
    record_positions_with_cuts hp hi
  let S : Positions d n P := ⟨G, A.waiting, I, base, old⟩
  have hS : List.ofFn S.old = p := hold
  have hlen : p.length = n := by simpa using congrArg List.length hS.symm
  have hshort : FL.ShortOffers S D := by
    intro j
    obtain ⟨ha, hb, hr⟩ := hcut j
    exact hg (cut j) ha (Nat.lt_succ_of_le hb) (base j) hr
  have hin : ∀ j z, S.offers j z → z ∈ V := by
    intro j z hz
    obtain ⟨ha, hb, hr⟩ := hcut j
    exact hspace (cut j) ha hb z ⟨base j, hr, hz⟩
  have hstock : Ledger.Paid T x (List.ofFn S.old) := by simpa only [hS] using hpaid
  have hends (i) : left i ≤ right i ∧ right i ≤ n :=
    ⟨(hbounds i).1, (hbounds i).2.trans_eq hlen⟩
  have hsep (i j) (hij : i < j) :
      ∃ t, right i < t ∧ t < left j ∧ s ≤ FL.reading R x S.old t := by
    simpa only [FL.reading, hS] using hpeaks i j hij
  obtain ⟨i, f, ⟨hoff, hbudget, hpay, htotal⟩, hread⟩ :=
    hlow S V T R x s left right hd hP hvalid hu hshort hsmall hin hRT hrank
      hstock hs hends hsep hK
  refine ⟨i, List.ofFn f, by simp [hlen], hreplace f hoff, ?_, hpay, ?_, ?_⟩
  · simpa only [hS] using hbudget
  · simpa only [hS] using htotal
  · simpa only [FL.reading] using hread

end VASS.Ordinary.Raw.Terminal.Retain
