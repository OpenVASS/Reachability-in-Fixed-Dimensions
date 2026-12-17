import Proofs.Upper.Preparation.Access
import Proofs.Upper.NativeGrowth.Elementary

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

open Travel
variable {L D X B V : ℕ} {U : Finset (Fin d)} {i : Fin d}

open Bounds

variable {α : Type} {F : Family α} {D L' : α → ℕ}

theorem provision_bound (hd : Within F D) (hl : Within F L') :
    Within F (fun a => provision (D a) (L' a)) := by
  have hm := hl.mul hl
  have hk := (((Within.const 2).mul hm).add (.const 1)).pow hd
  have hc := hk.mul ((((Within.const 2).mul ((hk.add (.const 1)).mul hm)).add (.const 1)).pow hd)
  have hp : Within F (fun a => priceSize (D a) (L' a) (L' a)) :=
    ((hd.add (.const 1)).mul (((hc.mul hl).mul hl).add (.const 1))).pow hd
  have hs : Within F (fun a => storedSize (D a) (L' a) 0) :=
    hl.mul ((Within.const (Store.width 0)).pow hd)
  have ho : Within F (fun a => obstruction (D a) (L' a)) :=
    (hd.mul hp).add (hs.mul (hd.mul (hp.mul hl)))
  have hn := Growth.native hd hl hl
  have h₁ := (Within.const 1).add hl
  have ha := hn.mul ((Within.const 2).mul (hl.mul h₁))
  have hg : Within F (fun a => gainBound (D a) (L' a)) :=
    ((ha.add (.const 1)).mul (hn.mul h₁)).add ha
  have hr : Within F (fun a => peak (D a) (L' a)) :=
    (((((Within.const 2).mul hl).add hl).add (hl.mul (hl.add hg))).add (.const 3)).pow
      (((hd.add (.const 3)).pow (hd.add (.const 1))).add (.const 1))
  exact ((hr.add hl).add hg).add ho

theorem budget : ∃ c, ∀ d L, d ≤ L → provision d L ≤ elementary c L := by
  let P := {a : ℕ × ℕ // a.1 ≤ a.2}
  let l := fun p : P => p.val.2
  have hl := elementary_start l
  obtain ⟨c,hc⟩ := provision_bound (D := fun p : P => p.val.1)
    (hl.lower (fun p => p.property)) hl
  exact ⟨c,fun d L h => hc ⟨(d,L),h⟩⟩

end VASS.Ordinary.Raw
