import Proofs.Upper.Transverse.Width
import Proofs.Upper.Transverse.Deviation

namespace VASS.Ordinary.Raw.Reward.Transverse

open Chain Travel Journey
variable {d L M N B D E F K T X R H W P Q S A U V Y Z p q r b : ℕ} {J : Journey d}
    {G H' w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {x y z a : Config d} {σ : ℤ}

def wide (L : ℕ) := scale L+scale L+1
def floor (L : ℕ) := 2*scale L+1
def err (L : ℕ) := margin L (wide L)
def demand (L U : ℕ) := U*wide L+1
def pad (L U : ℕ) := L*demand L U + err L
def cap (L U : ℕ) :=
  let A := pad L U + L
  let S := err L + L*A
  floor L+(S*(floor L+1))+(A+A+demand L U)+1

theorem units (L U : ℕ) :
    0 < cap L U ∧ floor L ≤ cap L U ∧
    (err L+L*(pad L U+L))*(floor L+1) ≤ cap L U ∧
    pad L U+L+(pad L U+L)+demand L U ≤ cap L U := by
  dsimp only [cap]
  omega

open Bounds

theorem size (a : ℕ) : ∃ b, ∀ L, cap L (elementary a L) ≤ elementary b L := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₀ : Within (elementaryFamily id) (fun _ => 1) := .const 1
  have ho := (h.mul (h.add h)).add Chart.allowance
  have hs : Within (elementaryFamily id) scale := (((h.add h).add h).add ho).add h₀
  have hw : Within (elementaryFamily id) wide := (hs.add hs).add h₀
  have hf : Within (elementaryFamily id) floor := ((Within.const 2).mul hs).add h₀
  have he : Within (elementaryFamily id) err :=
    ((h.mul hw).add (h.mul ((h₀.add h).add h))).add Chart.allowance
  have hn := ((h.elementary a).mul hw).add h₀
  have ht := ((h.mul hn).add he).add h
  have hm := he.add (h.mul ht)
  exact ((hf.add (hm.mul (hf.add h₀))).add ((ht.add ht).add hn)).add h₀

end VASS.Ordinary.Raw.Reward.Transverse
