import Proofs.Upper.LastSupply.Report
import Proofs.Upper.LastSupply.Side
import Proofs.Upper.SpanCatalogue.Theorem

/-! A failure at the first rank now produces a child with a frame,
a bound on every component, or a bound on the traversed bridges.
The number of such children keeps the original quota. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Linear Linear.Ordered Linear.Grouping Bounds Outer

variable {d r b L K N P M R E U l n m q : ℕ} {F Z : Journey d} {H : Space d} {s t : Chain d}
  {G w : List (Arc d)} {x y z : Config d} {A : Middle d} {T : Track d l} {I : Panel d l q}
  {f : Fin l → Row d} {a : Fin l → Fin q → ℕ}

theorem release_upper : ReleaseUpper := by
  obtain ⟨a,hn⟩ := side_piece
  obtain ⟨g,hg⟩ := outer_groups
  obtain ⟨c,hc⟩ := costs a 0
  obtain ⟨e,he⟩ := costs g 0
  have z := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (z.elementary c).pair (z.elementary e)
  refine ⟨b,?_⟩
  intro d r L U P F H J hd hp hf hu hh hj hlocal hknd
  have hbase := basic_costs hc L U
  have h₀ : L + elementary a (L+U) ≤ elementary b (L+U) :=
    hbase.1.trans (hb _).1
  have h₁ : 3 ≤ elementary b (L+U) :=
    (show 3 ≤ 3*(2*(L+elementary a (L+U))+1) by omega).trans
      (hbase.2.trans (hb _).1)
  have part {x w y} (h : Subpiece F x w y) := hn (U := U) F H J hd hp hf hu hh hj hknd h
  constructor
  · rintro ⟨u,v,z,hw,hu,hv,hl,hr⟩
    have h₁' : Subpiece F F.start u z := ⟨[],v,hw,.nil _,hu,hv⟩
    have h₂ : Subpiece F z v F.finish :=
      ⟨u,[],hw.trans (List.append_nil _).symm,hu,hv,.nil _⟩
    exact ((part h₁' hl).join (part h₂ hr)).trim (by omega) (by omega) h₀
  intro A W V X h hw hv ha
  have left := part ha.initial (ha.left.thin hw)
  have right := part ha.finalPart ((ha.right.thin hv).of_back ha.rest_run)
  have data := ha.core_data hf hu
  constructor
  · intro hne
    have hlt : cycleRank A.core.graph < dimension H := dim_lt (lt_of_le_of_ne data.space hne)
    have mid : Piece r P (L + elementary a (L+U)) 1 F.graph A.first A.last :=
      ⟨.visit A.core,⟨data.used.enlarge (Nat.le_add_right ..),by omega,
        fun _ => .inr (.inl (hlocal.restrict data.sub))⟩,data.represents,le_rfl⟩
    exact ((left.join mid).join right).trim (by omega) h₁ h₀
  rintro l E s K T hm hl hlen hT ⟨q,I,_,hi,M,R,m,f,hrep,_,hM,hR,_,_⟩
  subst hi
  let x := L+U+K+E
  have hx : E ≤ elementary 0 x := by
    exact le_trans (show E ≤ x+0 by unfold x; omega) (elementary_ge _ _)
  rcases hknd with hF | ⟨hF,hpos⟩
  · let N := L + elementary a (L+U) + Outer.productCost d l M R E P
    have hN : L + elementary a (L+U) ≤ N := Nat.le_add_right ..
    have hd' : dimension I.stem.space ≤ cycleRank F.graph := by
      rw [← hm]
      exact dim_le (cycleSpace_mono data.sub)
    have hv' : BoundUpdates F.graph N :=
      fun e ha i => (hf.updates e ha i).trans ((Nat.le_add_right ..).trans hN)
    have mid := reported_piece hT hd' hh hv' hrep (Nat.le_add_left ..)
    have all := (((left.enlarge hN le_rfl).join mid).join (right.enlarge hN le_rfl))
    have hp' := hF.1
    obtain ⟨_,hk,hs,_⟩ := hc d l L P 0 U M R E x (by unfold x; omega)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega) (Nat.zero_le _)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega) hx
    exact all.trim (by omega) ((show 1+2*l+1 ≤ 2*(L+1)+2 by omega).trans
      (hs.trans (hb x).1)) (hk.trans (hb x).1)
  · obtain ⟨C,D,hC,_⟩ := middle_catalogue d P
    obtain ⟨t,h'⟩ := (hg F A J W V T I m f C D hC hlocal hF hpos hd hj hw hv ha
      hm hl hT hrep).2
    have hlen := hf.length
    obtain ⟨hk,_,hs,_⟩ := he d l L P F.graph.length U M R E x (by unfold x; omega)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega) hx
    exact trim_framed hC hh h' (hs.trans (hb x).2) (hk.trans (hb x).2)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
