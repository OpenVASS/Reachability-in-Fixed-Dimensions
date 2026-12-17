import Proofs.Upper.Axes.Budget
import Proofs.Upper.Abundance.Walk

namespace VASS.Bounds.Within

open Linear

variable {α : Type} {F : Family α} {D M N T : α → ℕ}

theorem box_bound (hd : Within F D) (hn : Within F N) (hm : Within F M) :
    Within F (fun a => box (D a) (N a) (M a)) :=
  (((Within.const 2).mul ((hd.add (.const 1)).mul hm)).add (.const 1)).pow hn

theorem dual_bound (hd : Within F D) (hn : Within F N) (ht : Within F T) (hm : Within F M) :
    Within F (fun a => dualSize (D a) (N a) (T a) (M a)) := by
  have hk := (hd.add ht).add (.const 1)
  exact (((Within.const 2).mul (hn.add ht)).add hk).box_bound hk hm

theorem margin_bound (hd : Within F D) (hn : Within F N) (hm : Within F M) :
    Within F (fun a => marginSize (D a) (N a) (M a)) := by
  have hr := (((hn.add hn).add hn).add (.const 1)).box_bound (hd.add hn) (hm.add (.const 1))
  have hb := (hn.add hn).dual_bound hd hn (hm.add (.const 1))
  exact (hr.add hb).add (hn.mul ((hd.mul (hb.mul hm)).mul hr))

end VASS.Bounds.Within

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

open Travel
variable {L D X B V : ℕ} {U : Finset (Fin d)} {i : Fin d}

open Linear Bounds

theorem rates : ∃ c, ∀ d L m, d ≤ L → m ≤ (L+1)^L →
    m + m*L + rate d L (marginSize d m (L*L)) ≤ elementary c L := by
  let P := {p : ℕ × ℕ × ℕ // p.1 ≤ p.2.1 ∧ p.2.2 ≤ (p.2.1+1)^p.2.1}
  let s := fun p : P => p.val.2.1
  have hl := elementary_start s
  have hd : Within (elementaryFamily s) (fun p : P => p.val.1) :=
    hl.lower fun p => p.property.1
  have hm : Within (elementaryFamily s) (fun p : P => p.val.2.2) :=
    ((hl.add (.const 1)).pow hl).lower fun p => p.property.2
  have hb := hd.margin_bound hm (hl.mul hl)
  have hr := hb.add ((Within.const 2).mul (hl.mul (hd.mul (hb.mul hl))))
  obtain ⟨c,hc⟩ := (hm.add (hm.mul hl)).add hr
  exact ⟨c,fun d L m h h' => hc ⟨(d,L,m),h,h'⟩⟩

end VASS.Ordinary.Raw
