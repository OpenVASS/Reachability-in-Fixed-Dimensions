import Proofs.Upper.Unscanned.Access
import Proofs.Upper.Unscanned.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Finset

variable {d D p q L M B X : ℕ} {G w u v : List (Arc d)} {x y : Config d}
    {J U : Finset (Fin d)} {f : Fin d → ℕ}

open Bounds

theorem setup_bound {α : Type} {F : Bounds.Family α} {a t : α → ℕ} (hd : Within F a)
    (hl : Within F t) : Within F (fun i => setupCost (a i) (t i)) := by
  have hg : Within F (fun i => gainBound (a i) (t i)) :=
    (provision_bound hd hl).lower (by intro i;unfold provision;omega)
  have h₂ := (Within.const 2).mul hl
  have ht : Within F (fun i => Access.reserve (t i)) :=
    h₂.add (hl.mul ((h₂.mul (hl.pow hl)).add h₂))
  have hn : Within F (fun i => accessSize (a i) (t i)) :=
    ((((h₂.add hl).add (hl.mul (ht.add hg))).add (.const 3))).pow
      (((hd.add (.const 3)).pow (hd.add (.const 1))).add (.const 1))
  have hm := hl.mul hl
  have hk := (((Within.const 2).mul hm).add (.const 1)).pow hd
  have hc := hk.mul ((((Within.const 2).mul ((hk.add (.const 1)).mul hm)).add (.const 1)).pow hd)
  have hp : Within F (fun i => Travel.priceSize (a i) (t i) (t i)) :=
    ((hd.add (.const 1)).mul (((hc.mul hl).mul hl).add (.const 1))).pow hd
  have hb : Within F (fun i => blockCost (a i) (t i)) :=
    (hp.add (hd.mul hp)).add (hl.mul (hd.mul (hp.mul hl)))
  exact ((hn.add ht).add hg).add hb

theorem fixed_setup : FixedSetup := by
  let I := {a : ℕ × ℕ // a.1 ≤ a.2}
  let l := fun p : I => p.val.2
  have he := elementary_start l
  obtain ⟨c,hc⟩ := setup_bound (a := fun p : I => p.val.1) (he.lower (fun p => p.property)) he
  refine ⟨c,?_⟩
  intro d G J x y w L D hd hl hv hp hm hs hw B
  have hb : setupCost d L ≤ B := hc ⟨(d,L),hd⟩
  obtain ⟨h₁,h₂,h₃⟩ := links hs
  rcases setup_end hw h₁ h₃ hl hd hv hp hm hb J with h|h
  · exact .inl h
  rcases setup_end hw.reverse h₂ (across h₃) (by rw [back_length];exact hl)
      hd (reverse_update hv) hp hm hb J with ⟨i,hi,hi'⟩|hi
  · exact .inl ⟨i,hi,hi'.of_back hw⟩
  exact .inr ⟨h,hi⟩

end VASS.Ordinary.Raw.Terminal
