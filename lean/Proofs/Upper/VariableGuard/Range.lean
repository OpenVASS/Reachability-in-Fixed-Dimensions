import Statements.VariableGuard
import Proofs.Upper.RecursiveCosts.Theorem

/-! Pass the same cap through the query, including all
subintervals that inherit the small local graphs. -/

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

open Reservation (policy policy_holds square_le)

theorem fixed_range
    (hd₀ : d ≤ D) (hP₀ : P ≤ D) (hw₀ : Z.width ≤ D+1) (hD : D ≤ L)
    (hu : BoundUpdates G D) (hs : SmallKernel (silentSpace H A.waiting) D)
    (hcut : CutGraphs G A D a b)
    (hk : 1 ≤ k)
    (hX : travelFactor d (L+1) k n ≤ price s L)
    (hw : QuietOn G A H T P D (expanded L) r c s g μ R₀)
    (hv : Visits G A a b cs) (hn : cs.length ≤ L+1)
    (hp : Ledger.Paid T x (moves cs)) (hq : Quiet T (L+1) k n x cs)
    (hc : (Z.policy G A (silentSpace H A.waiting) T L c (r-1)).Accepts cs) :
    Query (Z.policy G A (silentSpace H A.waiting) T L c (r-1))
      x a b cs μ R₀ s₀ t₀ g := by
  by_cases hne : cs = []
  · subst cs
    cases hv
    exact Query.nil (fun _ hi => hp.start hi)
  obtain ⟨t,α,rfl,hat,_,_,hα,hf,he⟩ := quiet_input hq hk hn hv hne hp hX
  intro i j z _ _ hw'
  by_cases hz : Z.Ready G A (silentSpace H A.waiting) T x a t (moves cs) L
  · have h₀ := List.length_pos_of_ne_nil hne
    have h₁ : PoolsAt G A cs := hc.1 (by simp [policy])
    have h₂ : Subcones Z.cone cs := fun F hF z hz => (hc.2 F hF z hz).2
    have hL := square_le L
    obtain ⟨u,v,hwin,hans⟩ := hw (Z := Z.part (Reservation.units L cs.length))
      ⟨hd₀,hP₀,hw₀,hD.trans hL,hu,hs,hcut⟩ hat hv h₁ h₂
      (hn.trans (Nat.succ_le_succ hL)) hp (hz.units h₀ hn)
      hα hf (he.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (price.mono le_rfl hL)) hα)) i j z hw'
    refine ⟨u,v,hwin,SelectionRule.under_iff.mpr fun _ => ?_⟩
    rw [one_mul] at hans
    exact policy_holds hans h₀
  refine ⟨i,j,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono _ (Nat.le_add_left ..)) _).trans hw'⟩,
      SelectionRule.under_iff.mpr fun _ => ?_⟩
  intro _ _ i l hi hl _ hz'
  exact (hz (hz'.cut hi (by omega))).elim

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
