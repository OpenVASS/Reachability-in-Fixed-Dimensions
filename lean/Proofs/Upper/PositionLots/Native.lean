import Proofs.Upper.PositionLots.Weights

/-! Use one representative word at the projected base. Its original
edge inventory, rather than the order in the individual copies,
determines the update and observations. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}

theorem Pattern.Valid.word (he : e.Valid G S m B) :
    e.word G S ≠ [] ∧ (e.word G S : Multiset (Arc d)) = e.letters ∧
      Return G S S (Raw.Terminal.marking e.base) e.base.pc (e.word G S) := by
  rw [Pattern.word,dif_pos he.2.2]
  exact Classical.choose_spec he.2.2

theorem Pattern.Valid.length (he : e.Valid G S m B) :
    (e.word G S).length = e.letters.card := by
  rw [← he.word.2.1,Multiset.coe_card]

theorem offered (X : Place d) (u : Fin X.items.length) : X.items.get u ∈ X.pool :=
  Multiset.mem_toList.mp (List.get_mem _ _)

theorem native_limited {F : Shorten.Slot d I} (hg : F.Bounded k L) (X : Place d)
    (a : K) : Limited F.graph (nativeMap F X a) L := by
  rintro (⟨a',i⟩|j) e he
  · simp only [nativeMap]
    split
    · exact hg.updates e he i
    simp
  exact hg.rows j e he

variable [Fintype K] [Fintype I]

@[simp] theorem mem_sites : (a,i) ∈ sites Y t ↔ i ∈ (Y a t).free := by simp [sites]

theorem Table.native (ht : Table E k h D A W V Y b) (hn : t < h)
    (he : e ∈ (Y a t).pool) :
    (Tiles.native (D a) (Y a t) a t e).Valid h k E.edge E.size (sites Y) ∧
    (Tiles.native (D a) (Y a t) a t e).item.Limited
      (weight (Fintype.card (K × Fin d)) (Fintype.card I) E.edge) := by
  have hc := ht.chains a
  have hv := (hc.supply t).valid e he
  let S := (D a).guard \ (Y a t).free
  let Q : Query d Empty := ⟨(D a).graph,S,e.base,e.word (D a).graph S,Empty.elim⟩
  have hq : Q.Ready E.edge := ⟨hc.graph.length,hc.graph.updates,
    (fun j => nomatch j),⟨hv.word.2.2,fun j => nomatch j⟩⟩
  have hm : Q.Small E.size := by
    refine ⟨hv.length.le.trans (hv.2.1.trans ?_),fun i _ => (hv.1 i).trans ?_⟩ <;>
      unfold Band.size <;> omega
  have hf := native_limited hc.graph (Y a t) a
  refine ⟨lot_valid hn hq hm ((hc.ready t).rank he) hf ?_,lot_limited t hq hf⟩
  rintro ⟨a',i⟩ hi
  rw [nativeMap]
  refine if_neg ?_
  rintro ⟨rfl,h⟩
  exact hi (mem_sites.mpr h)

end VASS.Ordinary.Travel.Pricing.Tiles
