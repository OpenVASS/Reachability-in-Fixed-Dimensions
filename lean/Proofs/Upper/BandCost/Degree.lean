import Proofs.Upper.BandCost.Requests

/-! Both the next endpoint and the required multiplier have a common
degree. The number of edge identities occurs as an exponent because
types are counted by inventory. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Bounds Linear

variable {α : Type} {F : Family α} {D I J C L P R K H S : α → ℕ}
    {f g : α → ℕ → ℕ} {d i j c l a b m t k x y : ℕ}

theorem pass_cost (hd : Within F D) (hi : Within F I) (hj : Within F J)
    (hc : Within F C) (hl : Within F L) :
    Poly F (fun p m =>
      let E := buildBand (D p) (I p) (J p) (C p) (L p) m
      E.top + E.required (J p) + 2) := by
  have hs := Poly.fixed (Cost.precision hd hi hj hc hl)
  have hl' := Poly.fixed hl
  have hx := Poly.endpoint (F := F)
  have hbase := hl'.mul ((hx.add (.const 1)).pow hd)
  have hb := hs.mul (hbase.add ((hx.add hl').add (.const 1)))
  have hm := (hx.add hb).add (.const 1)
  have hr := hm.power hc
  have hp := Cost.requests hi hj hc hl hm
  have ht := hbase.mul ((hb.add (.const 1)).pow hl)
  have hn := hs.mul ((ht.add (.const 1)).mul ((hp.mul hr).add (.const 1)))
  have hu := (hn.mul hb).mul hl'
  have he := (Poly.const 10).mul hu
  have hcols := (((Poly.const 2).mul hl').add (.const 1)).pow hj
  have hreq := hs.mul (((Poly.const 1).add ((Poly.const 2).mul hu)).add
    (hcols.mul (hp.mul hr)))
  exact (he.add hreq).add (.const 2)

structure Parameters where
  d : ℕ
  i : ℕ
  j : ℕ
  price : ℕ
  edge : ℕ

def Parameters.size (p : Parameters) := p.d + p.i + p.j + p.price + p.edge

theorem Parameters.within :
    let F := elementaryFamily Parameters.size
    Within F Parameters.d ∧ Within F Parameters.i ∧ Within F Parameters.j ∧
      Within F Parameters.price ∧ Within F Parameters.edge := by
  have hs := elementary_start Parameters.size
  refine ⟨hs.lower ?_,hs.lower ?_,hs.lower ?_,hs.lower ?_,hs.lower ?_⟩ <;>
    intro p <;> unfold Parameters.size <;> omega

theorem elementary_degree :
    ∃ A : Parameters → ℕ, Within (elementaryFamily Parameters.size) A ∧
      ∀ p, 1 ≤ A p ∧ ∀ m,
        let E := buildBand p.d p.i p.j p.price p.edge m
        E.top + E.required p.j + 2 ≤ (m+2)^(A p) := by
  obtain ⟨hd,hi,hj,hc,hl⟩ := Parameters.within
  obtain ⟨A,hA,ha⟩ := pass_cost hd hi hj hc hl
  exact ⟨_,hA.add (.const 1),fun p => ⟨Nat.succ_pos _,fun m =>
    ((ha p m).inc (Nat.le_succ _)).le⟩⟩

theorem band_degree : BandDegree := by
  obtain ⟨A,⟨a,ha⟩,h⟩ := elementary_degree
  refine ⟨a,fun d i j c l => ?_⟩
  let p : Parameters := ⟨d,i,j,c,l⟩
  exact ⟨A p,(h p).1,ha p,(h p).2⟩

end VASS.Ordinary.Travel.Pricing.Tiles
