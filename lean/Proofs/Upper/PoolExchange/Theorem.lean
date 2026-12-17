import Proofs.Upper.PoolExchange.Balance

/-! One simultaneous movement pays the residual on all current
tests, for either sign and including the zero projection. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}

theorem pool_exchange : PoolExchange := by
  obtain ⟨e,he⟩ := face_pair
  refine ⟨e,?_⟩
  intro d P V D R T I Z x m p t r hv hc hb hp hm hd hz hs hq ht hr hpos hn hf hzero K hcost
  obtain ⟨u,v,hu,hw,huv,hdiff⟩ := he V D R T I Z x m p r hv hc hb hp hm hd hz ht hr hpos hn
  obtain ⟨θ,hθ,hle,hor⟩ := orient_pair V D R u v t.sum hs hq hu.outerFace.member
    hw.outerFace.member hf.1 huv hdiff hzero
  have hk : 1 ≤ K := by unfold K;omega
  have h : ∃ w, I.admits w ∧ Z.Settles V D (scaled (1/2) p ++ t) [w] := by
    rcases hor with h|h
    · exact exchange_one hz ht hr hpos hk hu hw hf hθ (hle.trans (single_cost_le _)) h hcost
    exact exchange_one hz ht hr hpos hk hw hu hf hθ (hle.trans (single_cost_le _)) h hcost
  obtain ⟨w,hw,hw'⟩ := h
  refine ⟨w,hw,hw',?_⟩
  intro i hi
  simpa only [List.sum_singleton,List.sum_append] using (hw'.account.on_tests hi).1

end VASS.Ordinary.Raw.Terminal.Redemption
