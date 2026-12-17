import Proofs.Upper.ScheduledRenewal.Base

/-! The inner induction follows the schedule, including the
failure continuation. On success restart the schedule on one
fewer type. A power of the schedule bound covers all restarts. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}

private theorem restart {D : Finset (Kind d P)} {b i : ℕ} [DecidableEq (Kind d P)]
    (hm : τ ∈ D) (hi : (b+1)^D.card ≤ i+1) :
    b * (b+1)^(D.erase τ).card ≤ i := by
  rw [← Finset.card_erase_add_one hm,pow_succ',Nat.succ_mul] at hi
  have h : 0 < (b+1)^(D.erase τ).card := by positivity
  omega

private theorem scheduled (h : TrialRules G A H Z T B U P n J N c r e f s g μ)
    (prev : ∀ D ⊂ kinds, ∀ v i,
      roundSize d P T.card * (roundSize d P T.card + 1)^D.card ≤ i →
      i ≤ N+1 → Response G A H Z T x B U n J N c r s μ D v i)
    (hs : Schedule (active (silentSpace H A.waiting) T x B kinds) (gapLabel B)
      (T.card+1) w k) (hl : k*(roundSize d P T.card+1)^kinds.card ≤ i)
    (hi : i ≤ N+1) :
    Response G A H Z T x B U n J N c r s μ kinds w i := by
  classical
  let b := roundSize d P T.card
  have hn : 1 ≤ (b+1)^kinds.card := Nat.pow_pos (Nat.succ_pos _)
  induction hs generalizing i with
  | plain hp =>
    rw [one_mul] at hl
    apply Response.plain h hp
    exact hn.trans hl
  | single Y =>
    rw [one_mul] at hl
    apply Response.single h (hn.trans hl) hi
  | @join u v m l _ _ ih₁ ih₂ =>
    rw [Nat.add_mul] at hl
    let j := m * (b+1)^kinds.card
    have hj : j + l * (b+1)^kinds.card ≤ i := hl
    have hji : j ≤ i := by omega
    rw [← Nat.add_sub_of_le hji]
    apply Response.join h
    · apply ih₁ (i := j) le_rfl
      exact hji.trans hi
    apply ih₂ (i := i-j)
    · change l * (b+1)^kinds.card ≤ i-j
      omega
    omega
  | @trial τ gs Y t ds Λ l hm hu hb _ ih =>
    rw [Nat.succ_mul] at hl
    have hj : l*(b+1)^kinds.card + (b+1)^kinds.card ≤ i := hl
    cases i with
    | zero => omega
    | succ i =>
      apply trial_answers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hm hu hb
      · intro ht
        exact prev _ (Finset.erase_ssubset ht) _ i (restart ht (by
          change (b+1)^kinds.card ≤ i+1
          omega)) (by omega)
      apply ih
      · change l*(b+1)^kinds.card ≤ i
        omega
      omega
  | widen _ hle ih =>
    apply ih ((Nat.mul_le_mul_right _ hle).trans hl)
    exact hi

theorem respond (h : TrialRules G A H Z T B U P n J N c r e f s g μ)
    (hl : roundSize d P T.card * (roundSize d P T.card+1)^kinds.card ≤ i)
    (hi : i ≤ N+1) :
    Response G A H Z T x B U n J N c r s μ kinds w i := by
  induction kinds using Finset.strongInductionOn generalizing w i with
  | _ D ih =>
    exact scheduled h (fun E hE v i => ih E hE (w := v) (i := i))
      (mark_schedule _ _ _ _) hl hi

theorem scheduled_renewal : ScheduledRenewal := by
  intro d P n J N c r e f s g a b G A H Z T x y B U μ R funds w V h hn hj hw hR
  have hl : roundSize d P T.card * (roundSize d P T.card + 1)^
      (Finset.univ : Finset (Kind d P)).card ≤ N+1 := by rwa [Finset.card_univ]
  have hs : 1/2 + ((Finset.univ : Finset (Kind d P)).card : ℝ)*fraction J ≤ 1 := by
    rw [Finset.card_univ]
    exact fraction.start hj
  have h₁ := respond h hl le_rfl y funds 1 R hw hs le_rfl hR
  simpa [scaled,div_self (show (N:ℝ) + 1 ≠ 0 by positivity)] using h₁

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
