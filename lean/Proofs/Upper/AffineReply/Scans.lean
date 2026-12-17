import Proofs.Upper.AffineReply.Source
import Proofs.Upper.PositiveReply.Theorem
import Proofs.Upper.NestedBatch.Theorem

/-! The known-level side of HD §4 is discharged. The unshifted
selection is needed only with the entering bounds of the original,
proper-middle and mixed-coordinate cases. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k B : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d} {G w : List (Arc d)} {J W : Finset (Fin d)}
    {x y : Config d} {H : Space d} {t : List (Chunk d)} {C : Chunk d}

theorem affine_three (hf : AffineSource G H C n L r) :
    Origin G H J C n L r B := by
  have hh (he : dimension H = 2*r) : Origin G H J C n L r B := by
    by_cases hl : G.length ≤ n
    · exact .ordinary he.ge (by omega) hl
    exact .unknown he (by omega)
  cases hf with
  | short h₁ h₂ hl _ => exact .ordinary h₁ h₂ hl
  | letters _ he => exact hh he
  | few _ he => exact hh he

theorem scans_affine (h : AffineRequests) : ScanAll := by
  obtain ⟨b,hb⟩ := routed_sources
  apply scans_with (T := @Routed) (b := b) hb
  obtain ⟨a,u,ha⟩ := positive_requests b
  obtain ⟨c,v,hc⟩ := three_requests b
  obtain ⟨f,w,hf⟩ := h
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨g,hg⟩ := ((e.elementary u).add (e.elementary v)).add (e.elementary w)
  refine ⟨a+c+f,g,?_⟩
  intro r hr _ d G H J C n L s h U hd hd' hl hv he hj hw ht ho hs
  have hq : elementary u n + elementary v n + elementary w n ≤ elementary g n := hg n
  rcases ho with hsource | ⟨hsmall,hle,hpos,hcase⟩
  · by_cases high : 4 ≤ r
    · exact (hf G H J C n L s h U high hd hd' hl hv he hj hw hsource hs).relax
        (by omega) (by omega)
    obtain rfl : r = 3 := by omega
    exact (hc G H J C n L s h U hd hd' hl hv he hj hw ht (affine_three hsource) hs).relax
      (by omega) (by omega)
  exact (ha G H J C n L s h U hr hd hd' hl hv he hj hw hs hsmall hle hpos hcase).relax
    (by omega) (by omega)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
