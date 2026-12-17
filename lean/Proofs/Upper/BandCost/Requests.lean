import Proofs.Upper.BandCost.Polynomial

/-! Only the entry bound of the final minor depends on the current
endpoint. In particular its number of rows is fixed independently of
all the positions that are present in the given words. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Bounds Linear

variable {α : Type} {F : Family α} {D I J C L P R K H S : α → ℕ}
    {f g : α → ℕ → ℕ} {d i j c l a b m t k x y : ℕ}

namespace Cost

theorem coefficient (hi : Within F I) (hc : Within F C) :
    Within F (fun p => Edits.coeff (I p) (C p)) :=
  ((Within.const 2).mul hc).mul (hi.add (.const 1))

theorem weight (hi : Within F I) (hj : Within F J) (hl : Within F L) :
    Within F (fun p => Tiles.weight (I p) (J p) (L p)) :=
  (Within.const 1).add ((hi.add hj).mul hl)

theorem precision (hd : Within F D) (hi : Within F I) (hj : Within F J)
    (hc : Within F C) (hl : Within F L) :
    Within F (fun p => Tiles.precision (D p) (I p) (J p) (C p) (L p)) := by
  have h := ((Within.const 8).mul (coefficient hi hc)).mul (hi.add (.const 1))
  have h' := ((hd.mul ((Within.const 14).add ((Within.const 17).mul hl))).add
    (.const 3)).add (((Within.const 5).mul hj).mul hl)
  exact (h.mul h').add (.const 6)

theorem records (hl : Within F L) (ha : Within F H) (hw : Within F S) :
    Within F (fun p => Records.size (L p) (H p) (S p)) :=
  ((Within.const 1).add ((hl.add (.const 1)).pow ((Within.const 2).mul
    (ha.mul hw)))).pow (hw.add (.const 1))

theorem tests (hi : Within F I) (hj : Within F J) (hk : Within F K)
    (hd : Within F D) : Within F (fun p => Edit.tests (I p) (J p) (K p) (D p)) := by
  have hs := ((Within.const 4).mul hk).mul ((Within.const 16).mul hd)
  have hw := (Within.const 3).mul hi
  have ha := ((hw.add (.const 1)).mul (.const 8)).mul
    ((Within.const 1).add (((Within.const 4).mul hk).mul hd))
  exact ((hs.add (.const 1)).pow hj).mul (records hs ha hw)

theorem rows (hi : Within F I) (hj : Within F J) (hc : Within F C)
    (hd : Within F D) :
    Within F (fun p => Edit.rowCount (I p) (J p)
      (Edit.tests (I p) (J p) (Edits.coeff (I p) (C p)) (D p))) :=
  (hi.add hj).add ((hi.add hj).add (hi.mul
    ((tests hi hj (coefficient hi hc) hd).add (.const 1))))

theorem requests (hi : Within F I) (hj : Within F J) (hc : Within F C)
    (hl : Within F L) (hf : Poly F f) :
    Poly F (fun p m => Edits.count (I p) (J p) (C p) (L p) (f p m)
      (Tiles.weight (I p) (J p) (L p))) := by
  have h := (((hf.power hc).mul hf).mul (.fixed (hl.add (.const 1)))).add (.const 1)
  exact (h.add (.const 1)).chunk (rows hi hj hc (weight hi hj hl))

end Cost

end VASS.Ordinary.Travel.Pricing.Tiles
