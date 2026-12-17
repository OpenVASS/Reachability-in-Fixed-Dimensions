import Proofs.Upper.ReturnPrices.Apply

namespace VASS.Ordinary.Raw.Terminal

open Matrix Linear.Timeline Travel.Pricing Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}
variable {H M : ℕ} {base : Fin n → Config d}
variable {Y : ℕ} {b₀ : Arc d} {u₀ w₁ : List (Arc d)}
    {ρ : Quote T (Fee d P)}

theorem priced_coefficient (a : ℕ) :
    ∃ c, 1 ≤ c ∧ ∀ d P L, d ≤ L → P ≤ L →
      selectionCost a 3 1 (pricedSize d P L) ≤ selectionCost c 3 1 L := by
  obtain ⟨b,hb⟩ := priced_bound
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨z,hz⟩ := (h.elementary b).add (.const a)
  refine ⟨a+(z+1),by omega,?_⟩
  intro d P L hd hp
  have he : pricedSize d P L + a ≤ elementary z L := (Nat.add_le_add_right
    (hb d P L hd hp) a).trans (hz L)
  have h₁ := he.trans (selectionCost.pad (by decide : 2 ≤ 3) (le_refl 1) (Nat.le_succ z))
  unfold selectionCost at h₁ ⊢
  rw [Nat.add_mul,Function.iterate_add_apply]
  exact Budget.iter_both le_rfl le_rfl (h₁.trans
    (Budget.iter_both le_rfl le_rfl (Nat.add_le_add_left (Nat.le_add_left ..) _)))

theorem return_prices : ReturnPrices := by
  rintro ⟨a,_,ha⟩
  obtain ⟨c,hc,hb⟩ := priced_coefficient a
  refine ⟨c,hc,?_⟩
  intro d G W T P L hd hp hl hg n S x y he _ _
  have hs : HighBound (pricedSize d P L) (selectionCost a 3 1 (pricedSize d P L)) := by
    intro m I J K _ _ _ hm hi hj Q E
    exact ha _ (by unfold pricedSize;omega) hm hi hj Q E
  intro N fi v hv
  exact high_job (S := S) hs (hb d P L hd hp) (by rw [he];exact hg)
    (by rw [he];exact hl) T x y v hv

theorem retention_from_high (h : HighPrices) : UniformRetention :=
  uniform_transfer (return_prices h)

end Retain
end VASS.Ordinary.Raw.Terminal
