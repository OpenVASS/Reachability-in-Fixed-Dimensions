import Proofs.Upper.BandLoop.Sparse

/-! Choose a band on the actual words. Only a majorant on the
numerical parameters of the loop remains in the hypotheses. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Shorten
open scoped Classical

variable {d k i j h t p q r L M R B H m n P N C l s x y α β : ℕ}
    {S : Finset (Fin d)} {E : Band} {u : Row d} {w : List (Arc d)} {Z : ℕ → Band}
    {I K U : Type} {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U}

theorem lower_high {F : Shorten.Slot d I} (hh : F.high w H) (hm : M ≤ H) :
    F.high w M := by
  rintro hn ⟨u,v,he,h⟩
  exact hh hn ⟨u,v,he,fun i hi => (h _ hi).trans (Int.ofNat_le.mpr hm)⟩

theorem band_loop : BandLoop := by
  intro d I K U _ _ k C L B D A W V hl hp hb hg ha hv hh hn
  let i := Fintype.card (K × Fin d)
  let j := Fintype.card I
  obtain ⟨t,ht,hf⟩ := sparse i j C hl D W
  obtain ⟨h₁,h₂⟩ := hb t ht
  let E := series d i j C L t
  have he : E.edge = L := edge_eq ..
  refine (band_edit E k C D A W V ?_ (priced _ _ _ _ _ hl) ?_ ?_ hv
    (fun a => lower_high (hh a) h₁) hf ((Nat.mul_le_mul_right _ h₂).trans_lt hn)).mono h₂
  · rwa [he]
  · rwa [he]
  rwa [he]

end VASS.Ordinary.Travel.Pricing.Tiles
