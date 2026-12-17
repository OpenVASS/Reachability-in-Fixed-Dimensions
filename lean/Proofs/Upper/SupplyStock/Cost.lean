import Proofs.Upper.SupplyStock.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem supply_cost : SupplyCost := by
  intro c
  let x (i : ℕ × ℕ × ℕ × ℕ) := i.1 + i.2.1 + i.2.2.1 + i.2.2.2
  have h := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) (fun i => i.1) :=
    h.lower fun i => by unfold x; omega
  have hp : Bounds.Within (elementaryFamily x) (fun i => i.2.1) :=
    h.lower fun i => by unfold x; omega
  have hn : Bounds.Within (elementaryFamily x) (fun i => i.2.2.1) :=
    h.lower fun i => by unfold x; omega
  have hk : Bounds.Within (elementaryFamily x) (fun i => i.2.2.2) :=
    h.lower fun i => by unfold x; omega
  have hm := ((Placed.chunkBound hd (hp.mul hp)).mul hp).mul hp
  have hl := (((hd.add hn).add hm).elementary c).mul ((hn.mul hk).add (.const 1))
  have hr := ((hd.add hk).add (.const 2)).pow (hn.add (.const 1))
  have hf := ((hk.mul hl).add hr).mul (hk.pow hn)
  have hb := (((Bounds.Within.const 2).mul hd).mul hf).add (.const 1)
  obtain ⟨a,ha⟩ := hl.add hb
  exact ⟨a,fun d P n K => ha (d,P,n,K)⟩

end Retain
end VASS.Ordinary.Raw.Terminal
