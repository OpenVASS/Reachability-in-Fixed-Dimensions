import Proofs.Upper.VariableGuard.Range

/-! Apply guarded retention once. Investigating a quiet range
may use an arbitrary common test budget k. -/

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

theorem variable_guard : VariableGuard := by
  obtain ⟨u,hu,hK⟩ := uniform_retention
  obtain ⟨v,hv⟩ := guarded_visits
  obtain ⟨w,_,hcap⟩ := spare_cost u v 0 0
  refine ⟨w,?_⟩
  intro d P D a b L e r c k G A H Z T x cs μ R V sc hD hr hd ih hab hcs hpool hsub hn hp hz
    hμ hR hpos hvisit hstore rule p q z hl
  have hP := hD.visits.trans hD.size
  have hsm := hD.small.mono hD.size
  let K := price u L
  let B := localize (Z.policy G A V T L c (r-1)) D
  have h₀ : 1 ≤ K := (show 1 ≤ L+u by omega).trans (selectionCost.ge ..)
  have h₁ := hK G A T P L sc.dim hP sc.length sc.updates
  have h₂ : SelectionTest B (unrestricted G A P) μ :=
    local_test (Reservation.guarded_test hr ih sc hsm hd ⟨hμ,hvisit,hpos,hstore⟩)
  have h₃ : (Z.policy G A V T L c (r-1)).Accepts cs :=
    Reservation.policy_accepts hcs hpool hsub sc.space
  obtain ⟨i,l,hwin,ans⟩ := hv G A T B (unrestricted G A P) (L+1) K
    k μ R p q h₂ hR h₀ h₁
    (fun _ _ _ _ hv hn _ hp hq hc => local_query fun hcut =>
      fixed_range (H := H) hD.dim hD.visits hD.width hD.size hD.updates hD.small hcut h₀
        (hcap d P L sc.dim hP).2.1 rule hv hn hp hq hc)
    a _ x cs hcs hn trivial hp h₃ p q z le_rfl le_rfl hl
  have h := ans hD.graphs hn (h₃.source hcs) a b le_rfl le_rfl hab hz
  exact ⟨i,l,hwin,(h.widen hz (units_nonneg ..) (units_le hn)).relax le_rfl
    (Nat.mul_le_mul_right _ hn) le_rfl le_rfl⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
