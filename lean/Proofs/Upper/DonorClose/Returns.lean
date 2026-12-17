import Statements.DonorClose
import Proofs.Upper.PendingSuccess.Theorem

/-! Donors that grant only free exchanges need no stock in the
prefix. Keep each donor's total on all the original tests. -/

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

namespace Donors

theorem exists_of_visits (hv : Visits G A a b ds) :
    ∃ bs : List (Sponsor d P), Donors ds bs := by
  induction hv with
  | nil => exact ⟨[],rfl,by simp⟩
  | @cons F _ ds hf _ ih =>
    obtain ⟨bs,he,hh⟩ := ih
    refine ⟨⟨F,0,hf.admits,le_rfl⟩::bs,?_,?_⟩
    · simp [he]
    intro B hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact rfl
    exact hh _ h

theorem find (hd : Donors ds funds) (he : E ∈ ds) :
    ∃ b ∈ funds, b.visit = E ∧ b.cap = 0 := by
  rw [← hd.1] at he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact ⟨b,hb,rfl,hd.2 _ hb⟩

theorem cost (hd : Donors ds funds) : buffer funds = 0 := by
  induction funds generalizing ds with
  | nil => rfl
  | cons b bs ih =>
    rw [buffer_cons,hd.2 _ List.mem_cons_self,zero_add]
    exact ih ⟨rfl,fun _ h => hd.2 _ (List.mem_cons_of_mem _ h)⟩

theorem original (hd : Donors ds funds) : deposits funds = moves ds := by
  rw [← hd.1]
  exact (List.flatMap_map Sponsor.visit Visit.moves funds).symm

theorem payment (hd : Donors ds funds) (hu : Outlay T funds δ u) :
    List.Forall₂ (PayAt T δ) ds u := by
  rw [← hd.1]
  have hh := hd.2
  clear hd
  induction hu with
  | nil => exact .nil
  | @cons b y bs v hy _ ih =>
    refine .cons ⟨hy.1,?_⟩ (ih (fun _ h => hh _ (List.mem_cons_of_mem _ h)))
    intro i hi
    have hl := hy.2 i hi
    rw [hh b List.mem_cons_self,Pi.zero_apply,mul_zero] at hl
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hl)

theorem returns (hd : Donors ds funds) (h : Pending Z V T funds δ x p q)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    Ledger.Paid T x q ∧ (∀ i ∈ T, q.sum i = p.sum i) ∧
    ∃ v, List.Forall₂ (PayAt T 1) ds v ∧ Z.Settles V T (p++moves ds) (q++v) := by
  obtain ⟨v,hv,he⟩ := (h.widen hδ hδ').settle
  refine ⟨by simpa only [hd.cost,smul_zero,add_zero] using h.paid,?_,v,
    hd.payment hv,by simpa [hd.original,scaled] using he⟩
  intro i hi
  have h₁ := h.bounds hi
  rw [hd.cost,Pi.zero_apply,mul_zero] at h₁
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h₁)

end Donors

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
