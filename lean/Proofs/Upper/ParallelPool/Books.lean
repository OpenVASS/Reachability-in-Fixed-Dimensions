import Statements.ParallelPool
import Proofs.Upper.FaceSections.Theorem

/-! Put unrelated physical movements on either side of an
exchange. The transaction and its limited credit do not change. -/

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

theorem append_scaled (α : ℝ) (p q : List (Stock d)) :
    scaled α (p++q) = scaled α p ++ scaled α q := List.map_append

theorem take_scaled (α : ℝ) (p : List (Stock d)) (k : ℕ) :
    (scaled α p).take k = scaled α (p.take k) := by simp [scaled]

theorem commute (p q : List (Stock d)) : Preserves (p++q) (q++p) := by
  constructor
  · rw [List.sum_append,List.sum_append,add_comm]
  rw [expense_append,expense_append,add_comm]

namespace Reservation.Settles

theorem coarsen (hs : Z.Settles V T m p) (he : Preserves p q) : Z.Settles V T m q := by
  obtain ⟨f,g,u,v,h,h₁,h₂,h₃⟩ := hs
  exact ⟨f,g,u,v,{ h with balance := h.balance.trans (he.append (.refl _)) },h₁,h₂,h₃⟩

theorem left (hs : Z.Settles V T m p) (he : Preserves q t) :
    Z.Settles V T (q++m) (t++p) := by
  obtain ⟨f,g,u,v,h,h₁,h₂,h₃⟩ := hs
  refine ⟨f,g,u,v,⟨h.subset,h.free,h.limited,?_⟩,h₁,h₂,h₃⟩
  rw [List.append_assoc,List.append_assoc t]
  exact he.append h.balance

theorem right (hs : Z.Settles V T m p) (he : Preserves q t) :
    Z.Settles V T (m++q) (p++t) :=
  ((hs.left he).transfer (commute m q)).coarsen (commute t p)

end Reservation.Settles

theorem one_offer (hx : I.admits p.sum) (hα : 0 ≤ α) :
    I.admits (scaled α p).sum := by rw [sum_scaled];exact hx.scale hα

theorem half_remainder (hσ : 1/2 ≤ σ) (hh : E.letter.admits x)
    (hv : E.Valid G A)
    (hs : Z.Settles V T (scaled (1/2) E.moves ++ scaled β t) [x]) :
    ∃ y, E.letter.admits y ∧ Z.Settles V T (scaled σ E.moves ++ scaled β t) [y] ∧
      ∀ i ∈ T, y i = σ*E.moves.sum i + β*t.sum i := by
  have h₀ := sub_nonneg.mpr hσ
  have h₁ := one_offer hv.admits h₀
  have h₂ : Preserves (scaled σ E.moves)
      (scaled (σ-1/2) E.moves ++ scaled (1/2) E.moves) := by
    simpa using split_allowance h₀ (by norm_num : (0:ℝ) ≤ 1/2) E.moves
  have h₃ := (hs.left (Preserves.refl (scaled (σ-1/2) E.moves))).coarsen (Preserves.single _)
  rw [← List.append_assoc,List.sum_append,List.sum_singleton] at h₃
  have he := h₃.transfer (h₂.append (.refl _))
  refine ⟨_,h₁.add hh,he,?_⟩
  intro i hi
  simpa only [List.sum_singleton,List.sum_append,sum_scaled,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] using (he.account.on_tests hi).1

end VASS.Ordinary.Raw.Terminal.Redemption
