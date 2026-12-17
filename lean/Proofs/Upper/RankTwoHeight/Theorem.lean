import Proofs.Upper.RankTwoHeight.Project

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}

namespace Heights

variable {f : Price d} {z : Stock d} {X Y Z : Stocking d}
variable {s : ℕ → Config d}

structure Data where
  dim : ℕ
  edges : ℕ
  change : ℕ

theorem budget : ∃ b, ∀ d L V, cost d L V ≤ elementary b (d+L+V) := by
  let size (D : Data) := D.dim+D.edges+D.change
  have e := elementary_start size
  have hd : Bounds.Within (elementaryFamily size) Data.dim := e.lower fun _ =>
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hl : Bounds.Within (elementaryFamily size) Data.edges := e.lower fun _ =>
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hv : Bounds.Within (elementaryFamily size) Data.change := e.lower fun _ =>
    Nat.le_add_left ..
  have hm := ((hd.add (.const 1)).mul ((hl.mul hv).add (.const 1))).pow hd
  have hn := hd.add ((Bounds.Within.const 2).mul hd)
  have hr := ((hd.mul hm).mul (.const 1)).mul
    (hd.mul (hn.mul (Framed.box_bound hn hd hm)))
  have hf := (hr.add (hd.mul (Framed.box_bound hd hd hm))).add (.const 1)
  have ht := hl.add (.const 1)
  have hw := hf.add ((ht.mul (hd.mul (hd.mul (.const 2)))).mul hv)
  obtain ⟨b,hb⟩ := ((hv.add (.const 1)).mul hw).pow ht
  exact ⟨b,fun d L V => hb ⟨d,L,V⟩⟩

end Heights

theorem rank_two_height : RankTwoHeight := by
  obtain ⟨b,hb⟩ := Heights.budget
  refine ⟨b,?_⟩
  intro d G W p q x w L V A hl hv hr hw hx ha hc u v he i hi
  exact (Heights.bound hl hv hr hw hx ha hc u v he i hi).trans
    (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (hb d L V)))

end VASS.Ordinary.Raw.Terminal
