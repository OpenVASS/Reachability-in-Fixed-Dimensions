import Statements.PrefixSupport
import Proofs.Upper.ParallelPool.Theorem

/-! One elementary coefficient covers the cost of the small
payments, the suffix peaks and the integral pair. -/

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
variable {r₃ B₀ s₀ M₀ U₁ K₃ A₀ : ℝ} {Z₀ : Reservation d}

theorem support_price (e f g : ℕ) : ∃ c, ∀ d n P B K,
    let E := elementary e (d+n+P+B)
    let U := elementary f (d+n+columnBound d P)
    let F := smallFee d n K E
    let A := elementary g (d+P)+2
    let C := elementary c (d+n+P+B+K)
    4*(((requestCost d K n + F:ℕ):ℝ) + F) ≤ C ∧
    (U:ℝ) * (U*(F:ℝ)+1) ≤ C ∧ 4*(A:ℝ) ≤ C := by
  let z (i : ℕ × ℕ × ℕ × ℕ × ℕ) := i.1+i.2.1+i.2.2.1+i.2.2.2.1+i.2.2.2.2
  have h := elementary_start z
  have hd : Bounds.Within (elementaryFamily z) Prod.fst := h.lower (by intro i;unfold z;omega)
  have hn : Bounds.Within (elementaryFamily z) (fun i => i.2.1) :=
    h.lower (by intro i;unfold z;omega)
  have hp : Bounds.Within (elementaryFamily z) (fun i => i.2.2.1) :=
    h.lower (by intro i;unfold z;omega)
  have hb : Bounds.Within (elementaryFamily z) (fun i => i.2.2.2.1) :=
    h.lower (by intro i;unfold z;omega)
  have hk : Bounds.Within (elementaryFamily z) (fun i => i.2.2.2.2) :=
    h.lower (by intro i;unfold z;omega)
  have hx := (budget_bound hd hp).lower
    (fun i => (rows_large i.1 i.2.2.1).trans (Nat.le_add_left ..))
  have he := ((((hd.add hn).add hp).add hb).elementary e)
  have hu := (((hd.add hn).add hx).elementary f)
  have ha := ((hd.add hp).elementary g).add (.const 2)
  have hr := ((hd.add hk).add (.const 2)).pow (hn.add (.const 1))
  have hf := he.mul ((Bounds.Within.const 2).add hr)
  have hl := (Bounds.Within.const 4).mul ((hr.add hf).add hf)
  have hv := hu.mul ((hu.mul hf).add (.const 1))
  obtain ⟨c,hc⟩ := (hl.add hv).add ((Bounds.Within.const 4).mul ha)
  refine ⟨c,?_⟩
  intro d n P B K E U F A C
  have h₀ : 4*(requestCost d K n + F + F) + U*(U*F+1) + 4*A ≤ C := hc (d,n,P,B,K)
  exact ⟨by exact_mod_cast (show 4*(requestCost d K n + F + F) ≤ C by omega),
    by exact_mod_cast (show U*(U*F+1) ≤ C by omega),
    by exact_mod_cast (show 4*A ≤ C by omega)⟩

end VASS.Ordinary.Raw.Terminal.Redemption
