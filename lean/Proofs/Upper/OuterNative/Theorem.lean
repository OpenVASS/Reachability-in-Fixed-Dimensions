import Proofs.Upper.OuterNative.Track
import Proofs.Upper.OuterNative.Report

/-! At an original interval the entering graph bounds the number
of visits before any products are formed. At rank five take r = 4. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

theorem outer_native : OuterNative := by
  obtain ⟨a,ha⟩ := thin_store
  refine ⟨a,?_⟩
  intro d L P U r F H J hd hf hp he hdim hj K
  have part := (ha F J H L U hd hf he hj).1
  have hM : elementary a (L+U) ≤ K := Nat.le_add_left ..
  have hL : L ≤ K := Nat.le_add_right ..
  constructor
  · rintro ⟨u,v,z,hw,hu,hv,hl,hr⟩
    have h₁ : Subpiece F F.start u z := ⟨[],v,hw,.nil _,hu,hv⟩
    have h₂ : Subpiece F z v F.finish :=
      ⟨u,[],hw.trans (List.append_nil _).symm,hu,hv,.nil _⟩
    obtain ⟨s,hs,hl'⟩ := part _ _ _ h₁ hl
    obtain ⟨t,ht,hr'⟩ := part _ _ _ h₂ hr
    exact ⟨_,(Outer.native_child hs hl' hdim hM).join (Outer.native_child ht hr' hdim hM)⟩
  intro A W V X Y hw hv hcut
  obtain ⟨s,hs,hl⟩ := part _ _ _ hcut.initial (hcut.left.thin hw)
  obtain ⟨t,ht,hr⟩ := part _ _ _ hcut.finalPart ((hcut.right.thin hv).of_back hcut.rest_run)
  have hc := hcut.core_data hf he
  constructor
  · intro hne
    have hlt : cycleRank A.core.graph < dimension H := dim_lt (lt_of_le_of_ne hc.space hne)
    have hm := Outer.native_visit (hc.used.enlarge hL)
      (show cycleRank A.core.graph ≤ r by omega) hc.represents
    exact ⟨_,((Outer.native_child hs hl hdim hM).join hm).join
      (Outer.native_child ht hr hdim hM)⟩
  intro heq
  refine ⟨Outer.native_track hc hp heq,?_⟩
  intro l q B M R E T I m g hlen htrack hI hrep
  subst hI
  let N := K + Outer.productCost d l M R E B
  have hb : K ≤ N := Nat.le_add_right ..
  have hd' : dimension I.stem.space ≤ cycleRank F.graph := by
    rw [← heq]
    exact dim_le (cycleSpace_mono hc.sub)
  have hu : BoundUpdates F.graph N := fun e ha i => (hf.updates e ha i).trans (hL.trans hb)
  obtain ⟨u,hm⟩ := Outer.native_reported htrack hd' hdim hu hrep (Nat.le_add_left ..)
  exact ⟨_,(((Outer.native_child hs hl hdim (hM.trans hb)).join hm).join
    (Outer.native_child ht hr hdim (hM.trans hb))).more (by omega)⟩

end VASS.Ordinary.Raw.Terminal
