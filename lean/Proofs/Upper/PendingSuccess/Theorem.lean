import Proofs.Upper.PendingSuccess.Discharge

/-! The two prefix decisions use common windows at every
remaining depth. Only the tail length is added to their combined
site coefficient. -/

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

theorem PendingService.relax (hs : PendingService G A Z V T funds δ x a b p M h n)
    (hm : M ≤ M') (ht : h' ≤ h) (hn : n ≤ n') :
    PendingService G A Z V T funds δ x a b p M' h' n' := by
  obtain ⟨t,hts,hl,he⟩ := hs
  exact ⟨t,hts.relax hm ht,hl.trans hn,he⟩

namespace PendingPlan

theorem stable :
    Stable (fun M t => PendingService G A Z V T funds δ x a b p M t (k*M^j)) :=
  fun hm ht hh => hh.relax hm ht (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hm j))

theorem relax (hp : PendingPlan G A Z V T funds δ x a b p c j k L h)
    (hc : c ≤ f₀) (hk : k ≤ n) (hl : L ≤ M) (ht : h' ≤ h) :
    PendingPlan G A Z V T funds δ x a b p f₀ j n M h' := by
  apply (NestedWindows.relax hp stable hc hk hl ht).map
  exact fun _ _ _ _ h' => h'.relax le_rfl le_rfl (Nat.mul_le_mul_right _ hk)

theorem sub (hp : PendingPlan G A Z V T funds δ x a b p c j k L h)
    (ha : i ≤ a) (hb : b ≤ l) :
    PendingPlan G A Z V T funds δ x i l p c j k L h := by
  apply NestedWindows.map hp
  rintro _ _ _ _ ⟨t,ht,hn,he⟩
  exact ⟨t,ht.sub ha hb,hn,he⟩

end PendingPlan

theorem pending_success : PendingSuccess := by
  intro d P a b c j k n L h G A Z V T R x bs B cs fs ds δ σ β α ε M F
    hδ hδ' hσ hβ hα hε hi ho hl hL hv ht hp hs hq
  have hw := NestedWindows.pair hs hq RankSelection.stable
  have h₁ := hw.relax
    (fun hm ht hh => ⟨RankSelection.stable hm ht hh.1,PendingPlan.stable hm ht hh.2⟩)
    le_rfl (Nat.le_add_right _ (F::ds).length) le_rfl le_rfl
  apply h₁.map
  intro N H hm hh hh'
  have ht' : AllRaised G A H F.last := fun _ hi => (ht _ hi).lower hh
  refine (PendingService.success hδ hδ' hσ hβ hα hε hi ho (hL.trans hm) hv ht' hp
    hh'.1 hh'.2).relax le_rfl le_rfl ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos (hl.trans hm))) _

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
