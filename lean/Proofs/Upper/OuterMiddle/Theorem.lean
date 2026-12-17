import Proofs.Upper.OuterMiddle.Track

/-! After any of the three local failures the entire interval
can be replaced by ordinary components of strictly smaller rank. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

theorem outer_middle : OuterMiddle := by
  obtain ⟨a,ha⟩ := thin_store
  refine ⟨a,?_⟩
  intro d L U F H J hd hf he hj K
  obtain ⟨part,_⟩ := ha F J H L U hd hf he hj
  have hM : elementary a (L+U) ≤ K := Nat.le_add_left ..
  have hL : L ≤ K := Nat.le_add_right ..
  constructor
  · rintro ⟨u,v,z,hw,hu,hv,hl,hr⟩
    have h₁ : Subpiece F F.start u z := ⟨[],v,hw,.nil _,hu,hv⟩
    have h₂ : Subpiece F z v F.finish :=
      ⟨u,[],hw.trans (List.append_nil _).symm,hu,hv,.nil _⟩
    obtain ⟨s,hs,hl'⟩ := part _ _ _ h₁ hl
    obtain ⟨t,ht,hr'⟩ := part _ _ _ h₂ hr
    exact (Outer.ordinary_child hs hl' hM).join (Outer.ordinary_child ht hr' hM)
  intro A W V X Y hw hv hcut
  obtain ⟨s,hs,hl⟩ := part _ _ _ hcut.initial (hcut.left.thin hw)
  obtain ⟨t,ht,hr⟩ := part _ _ _ hcut.finalPart ((hcut.right.thin hv).of_back hcut.rest_run)
  have hc := hcut.core_data hf he
  constructor
  · intro hne
    have hlt : cycleRank A.core.graph < dimension H := dim_lt (lt_of_le_of_ne hc.space hne)
    have hm := Outer.ordinary_visit hc.used.run (hc.used.length.trans hL)
      (fun a ha i => (hc.used.updates a ha i).trans hL) hlt hc.represents
    exact ((Outer.ordinary_child hs hl hM).join hm).join (Outer.ordinary_child ht hr hM)
  intro l r P M R E T I m g heq hI htrack hrep
  subst hI
  let B := K + Outer.productCost d l M R E P
  have hb : K ≤ B := Nat.le_add_right ..
  have hd' : dimension I.stem.space ≤ cycleRank F.graph := by
    rw [← heq]
    exact dim_le (cycleSpace_mono hc.sub)
  have hu : BoundUpdates F.graph B := fun a ha i => (hf.updates a ha i).trans (hL.trans hb)
  have hm := Outer.ordinary_track htrack hd' hu hrep (Nat.le_add_left ..)
  exact (((Outer.ordinary_child hs hl (hM.trans hb)).join hm).join
    (Outer.ordinary_child ht hr (hM.trans hb))).more (by omega)

end VASS.Ordinary.Raw.Terminal
