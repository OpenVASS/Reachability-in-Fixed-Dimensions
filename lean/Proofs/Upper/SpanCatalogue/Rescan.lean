import Proofs.Upper.SpanCatalogue.Columns
import Proofs.Upper.MiddleList.Panel

/-! On a further scan with full middle span, choose the central
visits and determinant before proposing the two sides. Only the
ambient subgraph inclusion is needed to reuse the catalogue. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r P M D : ℕ} {F Z : Journey d} {A : Middle d} {J : Finset (Fin d)}
  {C : Finset (Stock d)} {S : ℕ → Finset (Space d)}
  {T : Track d l} {B : Spine d l r}

theorem Track.Chosen.catalogue (h : T.Chosen Z.graph J M D B)
    (ht : T.Realizes Z.graph A.first A.middle A.last (cycleSpace Z.graph) P)
    (hc : SpanCatalogue d P C S) (hf : LocalBound F P) (hz : Z.graph ⊆ F.graph) :
    CatalogueBasis C T B D := by
  obtain ⟨n,a,c,_,hp,hd,he⟩ := h.basis
  have hn : (square B.matrix a c).det ≠ 0 := by
    intro heq
    rw [hd] at hp
    change 0 < (square B.matrix a c).det.natAbs at hp
    rw [heq] at hp
    exact (Nat.lt_irrefl 0) hp
  have hi := Spine.selected_independent hn
  have hs := Spine.selected_span he
  refine ⟨n,a,c,?_,square_rows hn,square_cols hn,hd,he,hi,hs,?_⟩
  · rw [← hs,dimension,finrank_span_eq_card hi,Fintype.card_fin]
  · intro i
    have hcy := (h.valid.cycles (c i).1 (c i).2).resolve_left (Spine.selected_nonempty hn i)
    rw [h.graph] at hcy
    have hin := (hc.subgraph F hf _ ((ht.sub (c i).1).trans hz)).1
    exact ⟨hcy,hin ⟨_,hcy,rfl⟩⟩

theorem catalogue_rescan : CatalogueRescan := by
  obtain ⟨a,ha⟩ := central_paths
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (e.add (e.mul e)).add ((e.add (.const 1)).elementary a)
  refine ⟨b,?_⟩
  intro d L P X Y U C S F Z A J V W hc hf hz hd hp hu hj hcut hne hspace
  have hcore := hcut.core_data hu (le_refl (cycleSpace Z.graph))
  obtain ⟨l,T,hl,ht⟩ := (middle_list Z A _ L hu hcore le_rfl hspace hne).1 P (hf.restrict hz)
  obtain ⟨r,D,B,hB⟩ := ha _ _ _ _ _ _ (ht.data hd hp hl hu hj)
  have h : L + L*L + elementary a (L+1) ≤ elementary b L := hb L
  obtain ⟨c,hc'⟩ := Track.Chosen.centre hB ht hu le_rfl hj hcut
    (B := elementary b L) (by omega) (by omega) (by omega)
  exact ⟨l,T,hl,ht,r,D,B,c,hc',Track.Chosen.catalogue hB ht hc hf hz⟩

end VASS.Ordinary.Raw.Terminal
