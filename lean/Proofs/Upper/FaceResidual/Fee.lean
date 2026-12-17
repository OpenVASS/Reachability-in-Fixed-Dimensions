import Statements.FaceResidual
import Proofs.Upper.PoolExchange.Theorem
import Proofs.Upper.PaidSections.Theorem

/-! A nonzero outside fee on an integral generator is at least
one. Every term has nonnegative fees, including mixed-sign rows. -/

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

theorem assigned_total (hc : Subcones J cs)
    (ha : Assigned Visit.letter Letter.generates cs p) : J.admits p.sum := by
  induction ha with
  | nil => exact .zero _
  | cons h _ ih =>
    rw [List.sum_cons]
    exact (hc _ List.mem_cons_self _ h).add
      (ih (fun _ he => hc _ (List.mem_cons_of_mem _ he)))

theorem scaled_preserves (hp : Preserves p q) (hα : 0 ≤ α) :
    Preserves (scaled α p) (scaled α q) := by
  constructor
  · rw [sum_scaled,sum_scaled,hp.1]
  rw [expense_scaled hα,expense_scaled hα]
  exact weighted_order hα hp.2

theorem weighted_travel (hα : 0 ≤ α) (T : Finset (Fin d)) (p : List (Stock d)) :
    travel T (scaled α p) = α*travel T p := by
  rw [travel,expense_scaled hα,mass_scale]
  rfl

theorem integral_expense (h : ∀ v ∈ p, IntegralChange v) : IntegralChange (expense p) := by
  induction p with
  | nil => exact .zero
  | cons v p ih =>
    rw [expense_cons]
    refine IntegralChange.add ?_ (ih (fun _ hv => h _ (List.mem_cons_of_mem _ hv)))
    intro i
    obtain ⟨a,ha⟩ := h v List.mem_cons_self i
    exact ⟨|a|,by simp [variation,ha]⟩

theorem integral_fee (h : ∀ v ∈ p, IntegralChange v) (J : Letter d B)
    (j : Fee d B) : ∃ a : ℤ, fees J j (allowance p) = a := by
  choose a ha using IntegralChange.total h
  choose b hb using integral_expense h
  rw [fees_allowance]
  rcases j with j|j|j
  · refine ⟨∑ i, Retain.row J j i * a i,?_⟩
    simp [spent,evaluate,ha]
  · exact ⟨b j+a j,by simp [spent,ha,hb]⟩
  exact ⟨b j-a j,by simp [spent,ha,hb]⟩

namespace Charge

noncomputable def bill (J : Letter d B) (Λ : Finset (Fee d B)) (p : List (Stock d)) :=
  ∑ i ∈ Λ, fees J i (allowance p)

theorem nonneg (h : J.admits p.sum) : 0 ≤ bill J Λ p :=
  Finset.sum_nonneg fun _ _ => fees_nonneg h _

theorem unit (h : J.admits p.sum) (hi : ∀ v ∈ p, IntegralChange v)
    (hf : ¬ ∀ i ∈ Λ, fees J i (allowance p) = 0) : 1 ≤ bill J Λ p := by
  push Not at hf
  obtain ⟨i,hi',hn⟩ := hf
  apply le_trans _ (Finset.single_le_sum (s := Λ) (f := fun j => fees J j (allowance p))
    (fun _ _ => fees_nonneg h _) hi')
  obtain ⟨a,ha⟩ := integral_fee hi J i
  have hp := lt_of_le_of_ne (fees_nonneg h i) (Ne.symm hn)
  change 1 ≤ fees J i (allowance p)
  rw [ha] at hp ⊢
  have : 0 < a := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ a by omega)

theorem scale (J : Letter d B) (Λ : Finset (Fee d B)) (p : List (Stock d)) (hα : 0 ≤ α) :
    bill J Λ (scaled α p) = α*bill J Λ p := by
  simp only [bill,allowance_scaled hα,map_smul,smul_eq_mul,Finset.mul_sum]

theorem add (J : Letter d B) (Λ : Finset (Fee d B)) (ht : Together p q t)
    (he : expense t = expense p + expense q) : bill J Λ t = bill J Λ p + bill J Λ q := by
  have hh : allowance t = allowance p + allowance q := Prod.ext ht.total he
  simp only [bill,hh,map_add,Finset.sum_add_distrib]

end Charge

end VASS.Ordinary.Raw.Terminal.Redemption
