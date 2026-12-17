import Proofs.Upper.PendingSuccess.Cancel

/-! The protected component can carry half the promised cap
until its prefix finishes. At the entrance to the pool only
the other sponsors need to remain outstanding. -/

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

namespace Plain

variable {debt : Sponsor d P} {funds : List (Sponsor d P)} {y₁ y₂ : Stock d}
variable {zs ys ts as' bs' : List (Site d)} {Y₀ Y₁ : Site d}

theorem protection_paid (h : Protection G A V Z T R a b x cs fs debt.visit ds β M₀)
    (hδ : δ ≤ 1/2) (hβ : 0 ≤ β)
    (hi : ∀ i ∈ R, debt.cap i = 0) (ho : ∀ i ∈ T \ R, debt.cap i ≤ β*M₀)
    (he : Preserves (moves fs) p) (hp : Ledger.Paid R x p) :
    Ledger.Paid T (β • x - δ • debt.cap) (scaled β p) := by
  intro t ht i hi'
  rw [List.prefix_iff_eq_take.mp ht,take_scaled,sum_scaled,Pi.sub_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases hr : i ∈ R
  · rw [hi i hr,mul_zero,sub_zero,← mul_add]
    exact mul_nonneg hβ (hp _ (List.take_prefix _ _) _ hr)
  have hout := Finset.mem_sdiff.mpr ⟨hi',hr⟩
  have h₁ := mul_le_mul_of_nonneg_left
    (h.reserve _ he _ (List.take_prefix t.length p) i hout) hβ
  have h₂ := mul_le_mul_of_nonneg_right hδ (show 0 ≤ debt.cap i from debt.nonneg i)
  linarith only [h₁,h₂,ho i hout]

theorem merged_paid
    (h : Ledger.Paid T (β • x - δ • debt.cap) (scaled β p))
    (g : Ledger.Paid T (σ • x + δ • buffer (debt::funds)) q)
    (hw : ∀ (T : Finset (Fin d)) (x y : Stock d),
      Ledger.Paid T x (scaled β p) → Ledger.Paid T y q → Ledger.Paid T (x+y) w) :
    Ledger.Paid T ((β+σ) • x + δ • buffer funds) w := by
  have ht := hw _ _ _ h g
  rw [buffer_cons,smul_add] at ht
  rw [add_smul]
  exact ht.mono (fun i _ => by simp only [Pi.add_apply,Pi.sub_apply];linarith only [])

theorem opening_le
    (hv : Outlay T funds δ v) (he : Preserves (moves fs) p)
    (hw : Preserves (scaled β p ++ q) w)
    (hq : Z.Settles V T
      (scaled σ (moves cs) ++ (scaled δ F.moves ++ scaled δ (deposits funds)))
      (q++y::v)) (i : Fin d) (hi : i ∈ T) :
    β*(x+(moves fs).sum) i + σ*(x+(moves cs).sum) i + δ*F.moves.sum i - y i ≤
      ((β+σ) • x + δ • buffer funds + w.sum) i := by
  have h₀ := (hq.account.on_tests hi).1
  have h₁ := (abs_le.mp (hv.total hi)).2
  simp only [List.sum_append,List.sum_cons,sum_scaled,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] at h₀
  rw [hw.1,List.sum_append,sum_scaled,he.1]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [h₀,h₁]

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
