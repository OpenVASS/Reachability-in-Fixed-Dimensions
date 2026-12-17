import Proofs.Upper.ParallelPool.First

/-! Add the two balances at each cut. The payment in the later
pool is counted exactly once, including for cuts after the pool. -/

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

namespace Parallel

theorem take_total (h : Together p q u) (t : List (Stock d)) (k : ℕ) :
    ((u++t).take k).sum = ((p++t).take k).sum + (q.take k).sum := by
  induction h generalizing k with
  | nil => simp
  | cons h ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.cons_append,List.take_succ_cons,List.sum_cons,ih]
      abel

theorem kept_paid
    (hz : Together m v u) (hr : ReadTail T F ds σ δ β y p v)
    (hw : Together (scaled β (m++t)) p w)
    (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hp : Ledger.Paid T x (u++t))
    (hq : Ledger.Paid T x₀ (pooled (F::ds)))
    (h₀ : ∀ i ∈ T, 0 ≤ z₀ i)
    (h : ∀ i ∈ T, β*x i + σ*x₀ i + δ*F.moves.sum i - y i ≤ z₀ i) :
    Ledger.Paid T z₀ w := by
  intro s hs i hi
  rw [List.prefix_iff_eq_take.mp hs]
  generalize s.length = k
  by_cases hk : k = 0
  · simpa [hk] using h₀ i hi
  have ha := hp _ (List.take_prefix k _) i hi
  rw [take_total hz,Pi.add_apply] at ha
  rw [(hw.take k).total,Pi.add_apply,take_scaled,sum_scaled,Pi.smul_apply,smul_eq_mul]
  rw [hr k (Nat.pos_of_ne_zero hk) i hi]
  linarith only [mul_nonneg hβ ha,
    mul_nonneg hσ (hq _ (List.take_prefix k _) i hi),h i hi]

end Parallel
end VASS.Ordinary.Raw.Terminal.Redemption
