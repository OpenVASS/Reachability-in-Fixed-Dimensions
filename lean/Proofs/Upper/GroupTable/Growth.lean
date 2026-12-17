import Statements.GroupTable
import Proofs.Upper.PriceRecursion.Theorem
import Proofs.Upper.Abundance.Growth

namespace VASS.Bounds.Within

variable {α : Type} {F : Family α} {D L H J : α → ℕ}

theorem chunk (hd : Within F D) (hl : Within F L) :
    Within F (fun a => Linear.chunkSize (D a) (L a)) := by
  have h := (((Within.const 2).mul hl).add (.const 1)).pow hd
  exact h.mul (h.box_bound hd hl)

open Ordinary.Travel

theorem access_grade (hd : Within F D) : Within F (fun a => accessGrade (D a)) := by
  have hp := ((hd.add (.const 3)).pow (hd.add (.const 1))).add (.const 1)
  exact (hd.add (.const 1)).mul ((hp.add hd).add (.const 20))

theorem access (hd : Within F D) (hl : Within F L) (hh : Within F H) :
    Within F (fun a => liftSize (D a) (L a) (L a) (H a)) ∧
    Within F (fun a => endSize (D a) (L a) (L a) (H a)) := by
  let M a := 2 + L a + H a
  have hm : Within F M := ((Within.const 2).add hl).add hh
  have he := hm.pow ((Within.const 2).pow ((Within.const 0).add hd.access_grade))
  have hu (a) : Thin (M a) 0 (L a) := Thin.basic (by unfold M; omega) (by unfold M; omega)
  have hv (a) : Thin (M a) 0 (H a) := Thin.basic (by unfold M; omega) (by unfold M; omega)
  exact ⟨he.lower fun a => ((hu a).lifted (hu a) (hv a)).size,
    he.lower fun a => ((hu a).ends (hu a) (hv a)).size⟩

theorem low (hd : Within F D) (hl : Within F L) (hh : Within F H) (hj : Within F J) :
    Within F (fun a => Pricing.lowSize (D a) (L a) (H a) (J a)) := by
  have ht := (hd.access hl hh).1
  have hb := (hd.chunk (ht.mul hl)).mul ht
  exact (hj.chunk ((hb.mul hl).add (.const 1))).mul hb

end VASS.Bounds.Within

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}

structure Increments (a : ℕ) : Prop where
  product : ∀ x, (x+1)*x ≤ elementary a x
  access : ∀ x d L H, d ≤ x → L ≤ x → H ≤ x → 2*endSize d L L H+1 ≤ elementary a x
  next : ∀ x d L H j, d ≤ x → L ≤ x → H ≤ x → j ≤ x → x+lowSize d L H j ≤ elementary a x

theorem increments : ∃ a, Increments a := by
  let s := fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1
  let D := fun p : ℕ × ℕ × ℕ × ℕ × ℕ => min p.2.1 p.1
  let L := fun p : ℕ × ℕ × ℕ × ℕ × ℕ => min p.2.2.1 p.1
  let H := fun p : ℕ × ℕ × ℕ × ℕ × ℕ => min p.2.2.2.1 p.1
  let J := fun p : ℕ × ℕ × ℕ × ℕ × ℕ => min p.2.2.2.2 p.1
  have hx := elementary_start s
  have hd : Within (elementaryFamily s) D := hx.lower (fun _ => min_le_right ..)
  have hl : Within (elementaryFamily s) L := hx.lower (fun _ => min_le_right ..)
  have hh : Within (elementaryFamily s) H := hx.lower (fun _ => min_le_right ..)
  have hj : Within (elementaryFamily s) J := hx.lower (fun _ => min_le_right ..)
  have hr := ((Within.const 2).mul (hd.access hl hh).2).add (.const 1)
  have hp := (hx.add (.const 1)).mul hx
  have hg := hx.add (hd.low hl hh hj)
  obtain ⟨a,ha⟩ := hp.pair (hr.add hg)
  refine ⟨a,fun x => (ha (x,0,0,0,0)).1,?_,?_⟩
  · intro x d l h hd hl hh
    have he := (Nat.le_add_right ..).trans (ha (x,d,l,h,0)).2
    simpa only [D,L,H,s,min_eq_left hd,min_eq_left hl,min_eq_left hh] using he
  intro x d l h j hd hl hh hj
  have he := (Nat.le_add_left ..).trans (ha (x,d,l,h,j)).2
  simpa only [D,L,H,J,s,min_eq_left hd,min_eq_left hl,min_eq_left hh,min_eq_left hj] using he

end CI

end VASS.Ordinary.Travel.Pricing
