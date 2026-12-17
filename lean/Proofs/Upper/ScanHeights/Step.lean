import Proofs.Upper.ScanHeights.Length

namespace VASS.Ordinary.Raw.Terminal

open Bounds Function Linear Linear.Ordered Linear.Grouping

variable {d k r X Y L M B E U h n : ℕ} {Z : ScanTask d}

namespace ScanTask

def capacity (a z x : ℕ) := elementary z x + elementary a (x+x)

theorem bound_step (a b c z : ℕ) :
    ∃ v, ∀ L x, L ≤ x →
      x < elementary v x ∧
      elementary c (Mixed.size L (capacity a z x)) ≤ elementary v x ∧
      elementary b (L+(x+L)) ≤ elementary v x := by
  have h := elementary_start (id : ℕ → ℕ)
  have hm := (h.elementary z).add ((h.add h).elementary a)
  have hk := ((h.add hm).add (h.mul hm)).elementary c
  have he := (h.add (h.add h)).elementary b
  obtain ⟨v,hv⟩ := ((h.add (.const 1)).add hk).add he
  refine ⟨v,fun L x hl => ?_⟩
  have ht : x+1 + elementary c (Mixed.size x (capacity a z x)) +
      elementary b (x+(x+x)) ≤ elementary v x := hv x
  have hs : Mixed.size L (capacity a z x) ≤ Mixed.size x (capacity a z x) :=
    Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl)
  have hu := elementary_mono c hs
  have hw := elementary_mono b (by omega : L+(x+L) ≤ x+(x+x))
  omega

theorem capacity_bound (a z : ℕ) (hx : X ≤ Y) (hl : L ≤ Y) :
    elementary z X ≤ capacity a z Y ∧
    Y ≤ capacity a z Y ∧ elementary a (L+Y) ≤ capacity a z Y := by
  have h₁ := elementary_mono z hx
  have h₂ := elementary_ge z Y
  have h₃ := elementary_mono a (Nat.add_le_add_right hl Y)
  unfold capacity
  omega

end ScanTask
end VASS.Ordinary.Raw.Terminal
