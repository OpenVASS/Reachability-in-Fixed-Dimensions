import Statements.WeightedTotals
import Proofs.Upper.PairReturn.Budget
import Proofs.Upper.SignedObservation.Theorem

/-! The triangle inequality charges the net displacement on
each block to its endpoints. Under normalized weights every
sum is still dominated in the original outside cone. -/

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
variable {r₀ r₁ r₂ τ₀ θ κ : ℝ} {p₀ p₁ q₀ q₁ : List (Stock d)}
    {w' w'' : ℕ → ℝ} {v₁' v₂' : Stock d}

theorem norm_add (T : Finset (Fin d)) (x y : Stock d) :
    travel T [x+y] ≤ travel T [x] + travel T [y] := by
  rw [mass_single,mass_single,mass_single,← mass_add]
  exact mass_le fun _ _ => abs_add_le _ _

theorem norm_scale (h : 0 ≤ α) (T : Finset (Fin d)) (z : Stock d) :
    travel T [α • z] = α * travel T [z] := weighted_travel h T [z]

theorem endpoints (hp : Ledger.Paid T x p) :
    travel T [p.sum] ≤ mass T x + mass T (x+p.sum) := by
  rw [mass_single,← mass_add]
  apply mass_le
  intro i hi
  have h₁ := hp.start hi
  have h₂ := hp.finish hi
  change |p.sum i| ≤ x i + (x+p.sum) i
  rw [Pi.add_apply] at h₂ ⊢
  exact abs_le.mpr (by constructor <;> linarith)

namespace Intervals

theorem ignore (T : Finset (Fin d)) (p : List (Stock d)) (x : Stock d) (hM : 0 ≤ U) :
    Intervals T U x p (scaled 0 p) 0 := by
  simpa only [zero_mul] using
    (block (p := p) (T := T) (x := x) (M := U) le_rfl zero_le_one
      (fun _ _ => by rwa [zero_mul]))

theorem displacement (hw : Intervals T U x p q α) (hp : Ledger.Paid T x p) :
    travel T [q.sum] ≤ α := by
  induction hw with
  | block ha =>
    rw [sum_scaled,norm_scale ha]
    exact mul_le_mul_of_nonneg_left (endpoints hp) ha
  | append _ _ ih ih' =>
    rw [List.sum_append]
    exact (norm_add ..).trans (add_le_add (ih hp.first) (ih' hp.last))

theorem pay (hw : Intervals T U x p q α) (hp : ∀ v ∈ p, Conic (Column V J₀ P) v) :
    Conic (Column V J₀ P) q.sum ∧ Budget J₀ p q := by
  induction hw with
  | @block y p β ha hb hcap =>
    clear hcap
    have h₁ : Conic (Column V J₀ P) p.sum := by
      induction p with
      | nil => exact .zero _
      | cons v p ih =>
        rw [List.sum_cons]
        exact (hp v List.mem_cons_self).add
          (ih fun _ h => hp _ (List.mem_cons_of_mem _ h))
    refine ⟨by rw [sum_scaled];exact h₁.scale ha,?_⟩
    exact full_grant (of_columns h₁).2 ha hb (budget_iff.mpr le_rfl)
  | append _ _ ih ih' =>
    obtain ⟨h₁,h₂⟩ := ih (fun _ h => hp _ (List.mem_append_left _ h))
    obtain ⟨h₃,h₄⟩ := ih' (fun _ h => hp _ (List.mem_append_right _ h))
    rw [List.sum_append]
    exact ⟨h₁.add h₃,combine_budgets h₂ h₄⟩

end Intervals

theorem cut_columns (hg : cycleSpace G ≤ H)
    (hc : Compatible Z G A P L a b) (hq : AtCuts G A a b q) :
    ∀ z ∈ q, Conic (Column (silentSpace H A.waiting) Z.cone P) z := by
  obtain ⟨cs,hv,_,hs,_⟩ := hc
  have hh := visit_columns G A H _ cs hg hv hs
  suffices ∀ {i p}, AtCuts G A i b p → a ≤ i →
      ∀ z ∈ p, Conic (Column (silentSpace H A.waiting) Z.cone P) z from this hq le_rfl
  intro i p hp
  clear hv hq
  induction hp with
  | nil => simp
  | cons hz hp ih =>
    intro hi z h
    rcases List.mem_cons.mp h with rfl|h
    · exact hh _ hi hp.le z hz
    exact ih hh (hi.trans (Nat.le_succ _)) _ h

theorem weighted_totals : WeightedTotals := by
  obtain ⟨c,hc⟩ := signed_observation
  refine ⟨c,?_⟩
  intro d P D a b L G A H Z T x p q u M F V hg hd hp hw hcom hq hz β hβ hb hpaid hint
  obtain ⟨hz',ha⟩ := hint.pay (cut_columns hg hcom hq)
  have h₁ := hint.displacement hpaid
  have h₂ := select_budget (hb.trans ha) (Preserves.single u)
  exact ⟨h₁,h₂,(hc V Z T x u.sum p hd hp hw hz hβ hz' h₂).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) (Nat.cast_nonneg _))⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
