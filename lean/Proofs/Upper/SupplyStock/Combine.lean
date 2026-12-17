import Proofs.Upper.SupplyStock.Align

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

/-- Add the supply to the retained aggregate, then make the payments.
The new suffix starts with exactly the credit certified by advancement. -/
theorem combine (hp : Ledger.Paid T x (q₀++q₁)) (hq : Ledger.Paid T 0 r₁)
    (ht : Ledger.Paid T (x+(q₀++q₁).sum+r₁.sum) t)
    (he : Preserves p ((q₀++q₁)++t)) (hr : Ledger.Paid T (x+p.sum+r₁.sum) r₂)
    (hv : Preserves u (r₁++r₂)) (hm : Together q₁ r₁ m) :
    Ledger.Paid T x (q₀++(m++t++r₂)) ∧ Preserves (p++u) (q₀++(m++t++r₂)) := by
  constructor
  · have hp' := hm.paid hp.last hq
    rw [add_zero] at hp'
    apply hp.first.append
    apply Ledger.Paid.append
    · apply hp'.append
      simpa only [List.sum_append,hm.total,add_assoc] using ht
    rw [← he.1] at hr
    simpa only [List.sum_append,hm.total,add_assoc,add_comm,add_left_comm] using hr
  · apply (he.append hv).trans
    apply Preserves.trans (q := q₀++((q₁++r₁)++t++r₂))
    · constructor
      · simp only [List.sum_append]; ac_rfl
      simp only [expense_append]
      exact le_of_eq (by ac_rfl)
    exact (Preserves.refl _).append
      ((hm.preserves.append (.refl _)).append (.refl _))

end Retain
end VASS.Ordinary.Raw.Terminal
