import Proofs.Upper.ParallelPool.Stock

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
variable {Λ : Finset (Fee d B)} {X' : ℕ} {es' : List (Visit d P)}
variable {vs us fs gs : List (Visit d P)} {k₀ e₀ K₁ K₂ E₁ E₂ E₃ : ℕ}
    {m₁ m₂ u₁ u₂ v₁ v₂ : List (Stock d)} {Ω : Finset (Letter d P)}
variable {bs : List (Visit d P)} {r₀ z₁ z₂ : Stock d}
    {m₀ p₀ q₀ r₁ r₂ t₁ t₂ : List (Stock d)}

theorem Parallel.account (hp : Preserves p (f++m++t++s)) (hβ : 0 ≤ β)
    (hs : Z.Settles V T (q++scaled β s) u)
    (hw : Together (scaled β (m++t)) u w) :
    Z.Settles V T (scaled β p ++ q) (scaled β f++w) := by
  have hb := hs.left (Preserves.refl (scaled β f ++ scaled β (m++t)))
  rw [List.append_assoc (scaled β f) (scaled β (m++t)) u] at hb
  refine (hb.coarsen ((Preserves.refl _).append hw.preserves)).transfer
    (((scaled_preserves hp hβ).append (.refl _)).trans ?_)
  constructor
  · simp only [append_scaled,List.sum_append]
    ac_rfl
  simp only [append_scaled,expense_append]
  exact le_of_eq (by ac_rfl)

open Parallel

theorem parallel_pool : ParallelPool := by
  intro d P a b j k l G A V T R D Z x cs us es vs fs F E m t s β y hu he hv hp h hβ hy hs σ δ z hσ _ hδ hz
  obtain ⟨u,ha,hb,hr⟩ := with_correction hu he hv hσ hy hs hδ hz
  have hm := (h.first.append h.last).scale hβ
  simp only [List.cons_append] at hm
  obtain ⟨w,hw,hw'⟩ := hm.add ha
  refine ⟨w,hw',?_,?_⟩
  · have H := Parallel.account h.account hβ hb hw
    simpa only [Parallel.remaining,List.append_assoc,List.cons_append] using H
  intro z₀ h₀ h₁
  obtain ⟨u',hu',hp'⟩ := adjusted_stock h
  rw [List.append_assoc] at hp'
  refine kept_paid hu' hr hw hβ (by linarith) hp'.last ?_ h₀ h₁
  have hh := ((hu.append he).append hv).coarsens.1
  rw [List.append_assoc cs (F::us), List.append_assoc cs, moves_append cs] at hp
  exact paid_coarsen hh hp.last

end VASS.Ordinary.Raw.Terminal.Redemption
