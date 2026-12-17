import Statements.MixedFlatten
import Statements.MixedRank
import Proofs.Upper.MixedTree.Normalize
import Proofs.Upper.Linear.Read

/-! Normal form for one joint call at any common bound of at least L+1. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

open Linear

variable {d h l L K n r m k : ℕ} {α : Type} {F : α → Journey d} {B : Fin n → Journey d}
  {s u v : Chain d} {t : Tree d α} {A : Head.Series d h} {x y z : Stocking d}

theorem flatten_at_rank : FlattenAtRank := by
  intro d r L K α F t ht hp hd hs hf hz hk
  have hl : L ≤ K := by omega
  obtain ⟨A,ha,ea,fa,la,pa⟩ := normalize_at ht hl
  have hc := counts t F
  refine ⟨A,_,t.gapVisits.get,?_,hc,ha.lengths,ea,(series_first A).trans fa,
    (series_last A).trans la,pa⟩
  refine ⟨hp.trans_le hl,hd.trans hl,by omega,?_,?_,?_,?_,?_,ha.low,ha.left,ha.right⟩
  · exact fun j => (ha.lengths j).trans ((Nat.add_le_add_right hs 1).trans hk)
  · rw [fa]
    exact hf.mono hl
  · rw [la]
    exact hz.mono hl
  · rw [Fintype.card_fin]
    omega
  · exact fun i => catalogue_at ht hl _ (List.get_mem _ i)

theorem flatten_at : FlattenAt := by
  intro d L K α F t ht hp hd hs hf hz hk
  obtain ⟨A,n,B,ha,h⟩ := flatten_at_rank (ready_four.mpr ht) hp hd hs hf hz hk
  refine ⟨A,n,B,?_,h⟩
  refine ⟨ha.pos,ha.dim,ha.count,ha.lengths,ha.first,ha.last,ha.catalogue,?_,
    ha.low,ha.left,ha.right⟩
  intro i
  obtain ⟨hi,hr⟩ := ha.ready i
  exact ⟨hi,by omega⟩

theorem flatten (ht : t.Valid F L) (hp : 0 < L) (hd : d ≤ L) (hs : (t.body F).size ≤ L)
    (hf : Bounded L (t.body F).first) (hz : Bounded L (t.body F).last) :
    ∃ A : Head.Series d t.items.length, ∃ n, ∃ B : Fin n → Journey d,
      Gaps A B (3*L+3) ∧ (∀ i, A.slot i = F (t.items.get i)) ∧
      ∀ k, A.chain.Closed k → (t.body F).Closed k := by
  obtain ⟨A,n,B,ha,_,_,ea,fa,la,pa⟩ :=
    flatten_at ht hp hd hs hf hz (show L+1 ≤ 3*L+3 by omega)
  refine ⟨A,n,B,ha,ea,?_⟩
  intro k hx
  unfold Chain.Closed at hx
  rw [fa,la] at hx
  exact pa _ _ k hx

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
