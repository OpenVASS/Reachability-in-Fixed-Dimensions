import Statements.PreparedStage
import Proofs.Upper.GroupTable.Theorem

namespace VASS.Bounds.Within

open Ordinary.Travel.Pricing Ordinary.Travel.Pricing.Shorten Linear

variable {α : Type} {F : Family α} {P L H M Z B C : α → ℕ}

theorem tree_cost (hp : Within F P) (hh : Within F H) (hl : Within F L) :
    Within F (fun x => Tree.treeCost (P x) (H x) (L x)) := by
  have hn := (hp.add (.const 1)).pow (hh.add (.const 1))
  have ho := hn.mul hp
  exact hn.mul ((hn.add ho).box_bound ho (hl.add (.const 1)))

theorem frame_size (hp : Within F P) (hl : Within F L) :
    Within F (fun x => frameSize (P x) (L x)) :=
  hl.add (((Within.const 2).mul hp).box_bound hp hl)

theorem price_constant (hp : Within F P) (hl : Within F L) {S : α → Setup}
    (hz : Within F (fun x => (S x).removal)) (hc : Within F (fun x => (S x).coeff)) :
    Within F (fun x => Ordinary.Travel.Pricing.constant (P x) (L x) (S x)) := by
  have hw := (hc.add (.const 1)).mul hc
  have ht := (hc.add (.const 1)).mul ((hw.add (.const 1)).mul (hc.mul hc))
  have hi := hp.frame_size (hz.mul hl)
  have hk := hp.tree_cost hp (hp.mul ((Within.const 1).mul hi))
  exact (((hw.add hc).add (.const 2)).add (hk.mul ht)).add (.const 1)

end VASS.Bounds.Within

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}
    {U : ℕ}

/-- The last two numerical fields suffice for estimating the cost functions. -/
def mock (z c : ℕ) : Setup := ⟨0,0,0,z,c,0,0,0⟩

def requirements (i j L B z c : ℕ) : ℕ :=
  let p := i+1
  let S := mock z c
  let A := start 0 i L B 0 0 0
  let v := nextSpace p L S
  100 + slots i + rows i j + p*(1*L) + p*(B*L) +
    slots i*z + (p*z+p*z) + p*(p*(v*L)) + v +
    (1+2*p) + (2*A.expense+2) + A.comparison + A.rateFactor S + A.chargeFactor S

structure Checks (i j L B z c m : ℕ) : Prop where
  large : 100 ≤ m
  count : slots i ≤ m
  rows : CI.rows i j ≤ m
  copy : (i+1)*(1*L) ≤ m
  equations : (i+1)*(B*L) ≤ m
  peaks : slots i*z ≤ m
  old : (i+1)*z+(i+1)*z ≤ m
  new : (i+1)*((i+1)*(nextSpace (i+1) L (mock z c)*L)) ≤ m
  space : nextSpace (i+1) L (mock z c) ≤ m
  width : 1+2*(i+1) ≤ m
  expense : 2*(start 0 i L B 0 0 0).expense+2 ≤ m
  compare : (start 0 i L B 0 0 0).comparison ≤ m
  rate : (start 0 i L B 0 0 0).rateFactor (mock z c) ≤ m
  charge : (start 0 i L B 0 0 0).chargeFactor (mock z c) ≤ m

theorem Checks.make (h : requirements i j L B z c ≤ m) : Checks i j L B z c m := by
  unfold requirements at h
  dsimp only at h
  constructor <;> omega

end CI

end VASS.Ordinary.Travel.Pricing
