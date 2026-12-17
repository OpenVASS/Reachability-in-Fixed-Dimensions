import Statements.PendingSuccess
import Proofs.Upper.MergePeaks.Theorem

/-! The movement returned by the clients is used immediately in
the tail. It occurs on both sides of the combined balance, with
exactly the same physical variation. -/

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

theorem Reservation.Settles.cancel_left (h : Z.Settles V T (s++p) (s++q)) :
    Z.Settles V T p q := by
  obtain ⟨f,g,u,v,h,h₁,h₂,h₃⟩ := h
  refine ⟨_,_,_,_,⟨h.subset,h.free,h.limited,?_⟩,h₁,h₂,h₃⟩
  have hb := h.balance
  rw [List.append_assoc,List.append_assoc] at hb
  obtain ⟨he,hh⟩ := hb
  have ht : (q++(g++v)).sum = (p++(f++u)).sum := by
    simp only [List.sum_append] at he ⊢
    exact add_left_cancel he
  rw [expense_append s,expense_append s] at hh
  exact ⟨ht,le_of_add_le_add_left hh⟩

namespace Plain

theorem splice_return (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (ht : (Z.part α).Settles V T (p++s++[y]++t) (m++u))
    (hq : (Z.part ε).Settles V T (q++(f++g)) (v++y::w)) :
    (Z.part (α+ε)).Settles V T (p++s++t++q++f++g) (m++v++u++w) := by
  have hh := ht.merge hα hε hq
  apply Reservation.Settles.cancel_left (s := [y])
  refine (hh.coarsen ?_).transfer ?_
  all_goals
    constructor
    · simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      ac_rfl
    simp only [expense_append,expense_cons,expense_nil,add_zero]
    exact le_of_eq (by ac_rfl)

theorem split_scaled_word (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hσ : δ ≤ σ)
    (p f t g : List (Stock d)) :
    Preserves (scaled (β+σ) (p++(f++t)) ++ g)
      (scaled β (p++(f++t)) ++ scaled (σ-δ) f ++ scaled σ t ++
        scaled σ p ++ scaled δ f ++ g) := by
  have h₀ : Preserves (scaled σ f) (scaled (σ-δ) f ++ scaled δ f) := by
    simpa using split_allowance (sub_nonneg.mpr hσ) hδ f
  apply Preserves.append _ (Preserves.refl _)
  apply (split_allowance hβ (hδ.trans hσ) _).trans
  rw [append_scaled σ,append_scaled σ]
  apply ((Preserves.refl _).append
    ((Preserves.refl _).append (h₀.append (.refl _)))).trans
  constructor
  · simp only [List.sum_append]
    ac_rfl
  simp only [expense_append]
  exact le_of_eq (by ac_rfl)

theorem settle_success (hα : 0 ≤ α) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hδ : 0 ≤ δ) (hσ : δ ≤ σ) (hp : Preserves (moves fs) p)
    (hw : Preserves (scaled β p ++ q) w)
    (ht : (Z.part α).Settles V T
      (scaled β (moves (cs++F::ds)) ++ scaled (σ-δ) F.moves ++ [y] ++ scaled σ (moves ds))
      (scaled β (moves fs) ++ u))
    (hq : (Z.part ε).Settles V T (scaled σ (moves cs) ++ (scaled δ F.moves ++ g))
      (q++y::v)) :
    (Z.part (α+ε)).Settles V T (scaled (β+σ) (moves (cs++F::ds)) ++ g)
      ((w++u)++v) := by
  refine ((splice_return hα hε ht hq).coarsen
    (((((scaled_preserves hp hβ).append (.refl _)).trans hw).append (.refl _)).append
      (.refl _))).transfer ?_
  rw [moves_append,moves_cons]
  exact split_scaled_word hβ hδ hσ ..

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
