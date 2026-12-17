import Proofs.Upper.SupplyStock.Rapid

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem supply_stock : SupplyStock := by
  obtain ⟨c,hc⟩ := advancer
  refine ⟨c,fun d P n K => ?_⟩
  intro L B
  obtain ⟨he,ha⟩ := hc d P n
  refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _),?_⟩
  intro G A T a b cs vs x hk ht h hv hn hp hg hr
  obtain ⟨β,hb,hs|⟨R,hr,hb',hf⟩⟩ := hr
  · rw [moves_append] at hp
    rw [List.length_append] at hn
    exact .inl (hg.left.slow hp.first hk (by omega) ht hb hs)
  right
  rintro bs us ds Ω rfl hu hd hs
  exact rapid hk ht h ha hv hn hp hg hb hr hb' hf hu hd hs

end Retain
end VASS.Ordinary.Raw.Terminal
