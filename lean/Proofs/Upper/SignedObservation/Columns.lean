import Statements.SignedObservation
import Proofs.Upper.EvenOptimization.Theorem
import Proofs.Upper.FaceResidual.Theorem

/-! A visit makes every column of its letter executable
at threshold zero. Thus the columns lie in the silent space
even when the outside cone might contain other vectors. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}
variable {w₀ : ℕ} {Γ' : Finset (Letter d P)}
variable {B₀ Y₀ : ℕ}
variable {e₀ f₀ f₁ j₁ b₁ : ℕ}
open Linear.Selection
variable {J₀ : Letter d B₀} {O : Finset (Fin d)}
    {Λ₀ : Finset (Fee d B₀)} {ls : List Unit}

theorem visit_columns : VisitColumns := by
  intro d P a b B G A H J cs hg hv hc
  induction hv with
  | nil => intro i ha hb;omega
  | @cons F b cs hf hv ih =>
    intro i hi hb z hz
    by_cases he : i ≤ F.last
    · apply (hf.include_moves i hi he z hz).mono
      intro v h
      have h₁ : F.letter.admits v := Conic.single h
      obtain ⟨Y,hY,rfl⟩ := hf.pool 0 (zero_raised G A _) _ h₁
      exact ⟨silent_site hg hY,hc F List.mem_cons_self _ h₁,Retain.letter_columns d P _ _ h⟩
    exact ih (fun _ h => hc _ (List.mem_cons_of_mem _ h)) i (by omega) hb z hz

theorem of_columns (hc : Conic (Column V J₀ P) z) : z ∈ V ∧ J₀.admits z := by
  refine ⟨?_,hc.trans fun _ h => h.2.1⟩
  obtain ⟨I,_,v,a,hv,_,rfl⟩ := hc
  exact V.sum_mem fun i _ => V.smul_mem _ (hv i).1

theorem aggregate_columns (hc : Assigned id (fun _ : Unit => Column V J₀ P) ls p) :
    p.sum ∈ V ∧ J₀.admits p.sum := by
  induction hc with
  | nil => exact ⟨V.zero_mem,.zero _⟩
  | cons hv _ ih =>
    obtain ⟨hv,hh⟩ := of_columns hv
    rw [List.sum_cons]
    exact ⟨V.add_mem hv ih.1,hh.add ih.2⟩

theorem mass_single (T : Finset (Fin d)) (z : Stock d) :
    travel T [z] = mass T (variation z) := by
  rw [travel,expense_cons,expense_nil,add_zero]

theorem zero_single (hz : ∀ i ∈ T, z i = 0) : travel T [z] = 0 := by
  rw [mass_single]
  exact Finset.sum_eq_zero fun _ hi => by simp [variation,hz _ hi]

theorem signed_unit (h : IntegralChange z) (hi : ¬ ∀ i ∈ T, z i = 0) :
    1 ≤ travel T [z] := by
  push Not at hi
  obtain ⟨i,hi,hn⟩ := hi
  rw [mass_single]
  exact (h.gap hn).trans (le_mass (x := variation z) hi (fun _ _ => abs_nonneg _))

theorem signed_small (h : Assigned id (fun _ : Unit => Column V J₀ P) ls p)
    (hi : ∀ v ∈ p, IntegralChange v) (hb : travel Finset.univ p ≤ (k : ℝ))
    (hf : ∀ v, Face V (fees J₀) (allowance m) β v → (∀ i ∈ T, v.1 i = 0) →
      ∀ i ∈ O, v.1 i = 0)
    (hΛ : ∀ j, fees J₀ j (allowance m) < β → j ∈ Λ₀) :
    travel O [p.sum] ≤ k * (travel T [p.sum] + Charge.bill J₀ Λ₀ p) := by
  obtain ⟨hs,hc⟩ := aggregate_columns h
  have h₀ : 0 ≤ Charge.bill J₀ Λ₀ p := Charge.nonneg hc
  have h₁ := travel_nonneg T [p.sum]
  have h₂ : travel O [p.sum] ≤ (k:ℝ) :=
    (mass_mono (Finset.subset_univ O) (fun _ _ => expense_nonneg [p.sum] _)).trans
      ((single_cost_le _).trans hb)
  by_cases he : ∀ i ∈ T, p.sum i = 0
  · by_cases hz : ∀ j ∈ Λ₀, fees J₀ j (allowance p) = 0
    · have hface : Face V (fees J₀) (allowance m) β (allowance p) :=
        ⟨hs,fees_nonneg hc,fun j hj => hz j (hΛ j hj)⟩
      rw [zero_single (z := p.sum) (hf _ hface he)]
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg h₁ h₀)
    exact h₂.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      ((Charge.unit hc hi hz).trans (le_add_of_nonneg_left h₁)))
  exact h₂.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    ((signed_unit (IntegralChange.total hi) he).trans (le_add_of_nonneg_right h₀)))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
