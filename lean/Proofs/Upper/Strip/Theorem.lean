import Proofs.Upper.Strip.Bound

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

open Store Bounds

def graphSize (s : ℕ) := s + s*width (capacity s)

theorem allowance (a : ℕ) :
    ∃ c, ∀ s, elementary a (graphSize s) ≤ elementary c s := by
  have h := elementary_start (id : ℕ → ℕ)
  have hc : Within (elementaryFamily id) capacity :=
    h.add ((h.mul (h.mul h)).mul h)
  have hg : Within (elementaryFamily id) graphSize :=
    h.add (h.mul (((Within.const 2).mul hc).add (.const 1)))
  exact hg.elementary a

theorem strip_scheme : StripScheme := by
  obtain ⟨a,ha⟩ := scheme_one
  obtain ⟨c,hc⟩ := allowance a
  refine ⟨c,?_⟩
  intro d G w x y i B L hd hl hv hg hw hr hi hx hs
  let Q := capacity (L+B)
  let f := Eliminate.unit i
  let M := graphSize (L+B)
  have hL : L ≤ M := (Nat.le_add_right L B).trans (Nat.le_add_right ..)
  have h₁ : (product G f Q).length ≤ M :=
    (length_bound ..).trans ((Nat.mul_le_mul_right _ (hl.trans (Nat.le_add_right L B))).trans
      (Nat.le_add_left ..))
  have h₂ : BoundUpdates (product G f Q) M :=
    fun _ h j => (hv _ (edge_facts h).1 j).trans hL
  have hbox := in_box hd hl hv hw hr hx hs
  obtain ⟨u,hu,_⟩ := forward hw hbox
  have hflat := ha _ _ _ _ M (hd.trans hL) h₁ h₂ (stored hg hi Q) hu
  exact (hflat.project hbox.start (hbox w [] y (List.append_nil _).symm hw)).weaken (hc _)

end VASS.Ordinary.Raw.Plane
