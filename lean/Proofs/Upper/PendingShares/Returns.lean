import Statements.PendingShares
import Proofs.Upper.PrefixSupport.Theorem

/-! Each later pool returns a single admitted movement. The
bounds on its discrepancy hold on all the current tests. -/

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

theorem buffer_cons (b : Sponsor d P) (bs : List (Sponsor d P)) :
    buffer (b::bs) = b.cap + buffer bs := by simp [buffer]

theorem deposits_cons (b : Sponsor d P) (bs : List (Sponsor d P)) :
    deposits (b::bs) = b.visit.moves ++ deposits bs := rfl

theorem buffer_nonneg (bs : List (Sponsor d P)) : 0 ≤ buffer bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [buffer_cons]
    exact add_nonneg b.nonneg ih

theorem cap_le (h : debt ∈ funds) : debt.cap ≤ buffer funds := by
  induction funds with
  | nil => simp at h
  | cons b bs ih =>
    rw [buffer_cons]
    rcases List.mem_cons.mp h with rfl|hh
    · exact le_add_of_nonneg_right (buffer_nonneg _)
    exact (ih hh).trans (le_add_of_nonneg_left b.nonneg)

theorem discrepancy_add {x y v w a b : ℝ} (hx : |x-y| ≤ a) (hy : |v-w| ≤ b) :
    |(x+v)-(y+w)| ≤ a+b := by
  rw [show x+v-(y+w) = x-y+(v-w) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

theorem Sponsor.Returns.add (h : Sponsor.Returns T δ debt y₁)
    (h' : Sponsor.Returns T ε debt y₂) : Sponsor.Returns T (δ+ε) debt (y₁+y₂) := by
  refine ⟨h.1.add h'.1,?_⟩
  intro i hi
  rw [Pi.add_apply,add_mul,add_mul]
  exact discrepancy_add (h.2 i hi) (h'.2 i hi)

theorem Sponsor.untouched (b : Sponsor d P) (T : Finset (Fin d)) (hδ : 0 ≤ δ) :
    Sponsor.Returns T δ b (scaled δ b.visit.moves).sum := by
  refine ⟨one_offer b.admitted hδ,?_⟩
  intro i _
  rw [sum_scaled,Pi.smul_apply,smul_eq_mul,sub_self,abs_zero]
  exact mul_nonneg hδ (b.nonneg _)

namespace Outlay

theorem together (hu : Outlay T funds δ u) (hv : Outlay T funds ε v) :
    ∃ w, Together u v w ∧ Outlay T funds (δ+ε) w := by
  induction hu generalizing v with
  | nil => cases hv;exact ⟨[],.nil,.nil⟩
  | cons hx _ ih =>
    cases hv with
    | cons hy hl =>
      obtain ⟨w,hw,ht⟩ := ih hl
      exact ⟨_,.cons hw,.cons (hx.add hy) ht⟩

theorem total (hu : Outlay T funds δ u) (hi : i₀ ∈ T) :
    |u.sum i₀ - δ*(deposits funds).sum i₀| ≤ δ*buffer funds i₀ := by
  induction hu with
  | nil => simp [deposits,buffer]
  | cons hy _ ih =>
    rw [List.sum_cons,buffer_cons,deposits_cons,List.sum_append,Pi.add_apply,Pi.add_apply,
      Pi.add_apply,mul_add,mul_add]
    exact discrepancy_add (hy.2 _ hi) ih

theorem original (T : Finset (Fin d)) (bs : List (Sponsor d P)) (hδ : 0 ≤ δ) :
    ∃ u, Outlay T bs δ u ∧ Preserves (scaled δ (deposits bs)) u := by
  induction bs with
  | nil => exact ⟨[],.nil,.refl _⟩
  | cons b bs ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨_,.cons (b.untouched T hδ) hu,?_⟩
    rw [deposits_cons,append_scaled]
    exact (Preserves.single _).append he

end Outlay

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
