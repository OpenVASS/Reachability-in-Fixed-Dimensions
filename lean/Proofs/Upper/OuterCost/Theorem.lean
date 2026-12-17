import Proofs.Upper.OuterCost.Count
import Proofs.Upper.OuterCost.Chain

/-! The two estimates are uniform in the physical dimension. -/

namespace VASS.Ordinary.Raw.Terminal

namespace Outer

structure Parameters where
  d : ℕ
  l : ℕ
  L : ℕ
  P : ℕ
  n : ℕ
  U : ℕ
  M : ℕ
  R : ℕ
  E : ℕ

def Parameters.size (x : Parameters) := current x.d x.l x.L x.P x.n x.U x.M x.R x.E

def Parameters.total (a : ℕ) (x : Parameters) :=
  let B := price x.d x.l x.M x.R x.E x.P
  let Q := cost x.d x.L x.P (x.L+x.n*x.P) B
  let K := x.L + elementary a (x.L+x.U) + productCost x.d x.l x.M x.R x.E x.P
  B + (Q + elementary a (x.L+x.U)) + K + (2*(x.L+1)+2) + ((2*x.l+3)*(2*K+1)+2)

theorem total_bound (a : ℕ) :
    Bounds.Within (elementaryFamily Parameters.size) (Parameters.total a) := by
  let F := elementaryFamily Parameters.size
  have h := elementary_start Parameters.size
  have hd : Bounds.Within F Parameters.d := h.lower fun p => by
    unfold Parameters.size current
    omega
  have hl : Bounds.Within F Parameters.l := h.lower fun p => by
    unfold Parameters.size current
    omega
  have hL : Bounds.Within F Parameters.L := h.lower fun p => by
    unfold Parameters.size current
    omega
  have hp : Bounds.Within F Parameters.P := h.lower fun p => by
    unfold Parameters.size current
    omega
  have hn : Bounds.Within F Parameters.n := h.lower fun p => by
    unfold Parameters.size current
    omega
  have hu : Bounds.Within F Parameters.U := h.lower fun p => by
    unfold Parameters.size current
    omega
  have hm : Bounds.Within F Parameters.M := h.lower fun p => by
    unfold Parameters.size current
    omega
  have hr : Bounds.Within F Parameters.R := h.lower fun p => by
    unfold Parameters.size current
    omega
  have he : Bounds.Within F Parameters.E := h.lower fun p => by
    unfold Parameters.size current
    omega
  have hb := price_bound hd hl hm hr he hp
  have hq := cost_bound hd hL hp (hL.add (hn.mul hp)) hb
  have ht := (hL.add hu).elementary a
  have hk := (hL.add ht).add (product_bound hd hl hm hr he hp)
  have htwo : Bounds.Within F (fun _ => 2) := .const 2
  have hframe := (htwo.mul (hL.add (.const 1))).add htwo
  have hlow := (((htwo.mul hl).add (.const 3)).mul ((htwo.mul hk).add (.const 1))).add htwo
  exact (((hb.add (hq.add ht)).add hk).add hframe).add hlow

end Outer

theorem outer_cost : OuterCost := by
  constructor
  · obtain ⟨c,hc⟩ := Outer.count_budget
    exact ⟨c,fun C D H h => ⟨Outer.count_le h H,hc _ _⟩⟩
  · intro a
    obtain ⟨c,hc⟩ := Outer.total_bound a
    refine ⟨c,?_⟩
    intro d l L P n U M R E B Q K N
    have ht : B + (Q + elementary a (L+U)) + K + (2*(L+1)+2) + ((2*l+3)*(2*K+1)+2) ≤ N :=
      hc ⟨d,l,L,P,n,U,M,R,E⟩
    omega

end VASS.Ordinary.Raw.Terminal
