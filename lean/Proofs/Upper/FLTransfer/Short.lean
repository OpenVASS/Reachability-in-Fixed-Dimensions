import Proofs.Upper.FLTransfer.Cuts
import Statements.LocalGraphs

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

/-- Every recorded offer can be computed on a small graph, even at the final cut. -/
theorem record_positions_short {d P a b D : ℕ} {G : List (Arc d)} {A : Chunk d}
    {p : List (Stock d)} {I : Letter d P} (hs : OfferedList G A a b p)
    (hi : ∀ k, a ≤ k → k ≤ b → ∀ v, OfferedAt G A k v → I.admits v)
    (hg : Outer.CutGraphs G A D a (b+1)) :
    ∃ (n : ℕ) (base : Fin n → Config d) (old : Fin n → Stock d),
      let S : Positions d n P := ⟨G, A.waiting, I, base, old⟩
      List.ofFn old = p ∧ S.Valid ∧
        (∀ f, (∀ t, S.offers t (f t)) → OfferedList G A a b (List.ofFn f)) ∧
        ∀ j, ∃ Q ⊆ G, Q.length ≤ D ∧
          S.offers j = Offers Q A.waiting (base j).pc (marking (base j)) := by
  obtain ⟨n,base,old,hp,hv,hf,cut,_,hc⟩ := record_positions_with_cuts hs hi
  refine ⟨n,base,old,hp,hv,hf,?_⟩
  intro j
  obtain ⟨ha,hb,hr⟩ := hc j
  exact hg (cut j) ha (Nat.lt_succ_of_le hb) (base j) hr

end VASS.Ordinary.Raw.Terminal.Retain
