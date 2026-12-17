import Proofs.Upper.MixedRoute.Trim
import Proofs.Upper.OuterGroups.Theorem
import Proofs.Upper.SpanCatalogue.Theorem

/-! A proper middle or a divided scan never needs a catalogue.
On a price report, use the entering graph bound or, for a framed
interval, the catalogue in the entering local bound. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Linear.Ordered Linear.Grouping Bounds

theorem five_interval : FiveInterval := by
  obtain ⟨a,hn⟩ := outer_native
  obtain ⟨g,hg⟩ := outer_groups
  obtain ⟨c,hc⟩ := costs a 0
  obtain ⟨e,he⟩ := costs g 0
  have z := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (z.elementary c).pair (z.elementary e)
  refine ⟨b,?_⟩
  intro d L U P F H J hd hp hf hu hh hj
  have hbase := basic_costs hc L U
  have h₀ : L + elementary a (L+U) ≤ elementary b (L+U) :=
    hbase.1.trans (hb _).1
  have h₁ : 3 ≤ elementary b (L+U) :=
    (show 3 ≤ 3*(2*(L+elementary a (L+U))+1) by omega).trans
      (hbase.2.trans (hb _).1)
  obtain ⟨divided,cut⟩ := hn (U := U) (P := L) (r := 4) F H J hd hf hf.length hu hh hj
  constructor
  · intro h
    obtain ⟨s,hs⟩ := divided h
    exact trim_native hs (by omega) (by omega) h₀
  intro A W V X h hw hv ha
  constructor
  · intro hne
    obtain ⟨s,hs⟩ := (cut A W V X h hw hv ha).1 hne
    exact trim_native hs (by omega) h₁ h₀
  rintro l B E s K T hm hl hB ht hT ⟨r,I,_,hi,M,R,m,f,hrep,_,hM,hR,_,_⟩
  let x := L+U+K+E
  have hx : E ≤ elementary 0 x := by
    exact le_trans (show E ≤ x+0 by unfold x; omega) (elementary_ge _ _)
  rcases ht with ⟨hF,ht⟩ | ⟨hF,hpos,hlocal,hle⟩
  · have small := hn (U := U) (P := P) (r := 4) F H J hd hf hF hu hh hj
    obtain ⟨t,h'⟩ := ((small.2 A W V X h hw hv ha).2 hm).2 T I m f ht hT hi hrep
    obtain ⟨_,hk,hs,_⟩ := hc d l L B 0 U M R E x (by unfold x; omega)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega) (Nat.zero_le _)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega) hx
    exact trim_native h' le_rfl ((show 2*(P+1)+2 ≤ 2*(L+1)+2 by omega).trans
      (hs.trans (hb x).1)) (hk.trans (hb x).1)
  · subst hi
    obtain ⟨C,D,hC,_⟩ := middle_catalogue d P
    obtain ⟨t,h'⟩ := (hg F A J W V T I m f C D hC hlocal hF hpos hd hj hw hv ha
      hm hl (raise_track hT hle) hrep).2
    have hlen := hf.length
    obtain ⟨hk,_,hs,_⟩ := he d l L P F.graph.length U M R E x (by unfold x; omega)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega) hx
    exact trim_framed hC hh h' (hs.trans (hb x).2) (hk.trans (hb x).2)

end VASS.Ordinary.Raw.Terminal.Mixed
