import Proofs.Upper.DetectingSchedule.Trial

/-! The marked schedule spends one unit per trial. A success
terminates this schedule because the recursive call is on a
proper subset. The number of fragments never enters the count. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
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

theorem Rules.respond (h : Rules G A H T B U β P n W g L c r e k μ)
    (hs : Schedule (tags (silentSpace H A.waiting) T B) (gapLabel B) (T.card+1) w i) :
    Reply G A T B U β n c r k μ w i := by
  induction hs with
  | @plain w ho =>
    intro a b x R hw hR
    rw [one_mul,one_mul]
    cases w using List.reverseRecOn with
    | nil =>
      intro ha
      have he := end_eq hw.visits (.nil _)
      omega
    | append_singleton u Y =>
      exact (h.unmarked hw ho hR).grow le_rfl (Nat.le_add_left ..)
  | single Y =>
    intro a b x R hw _
    rw [one_mul,one_mul]
    exact (h.one hw).grow (Nat.succ_pos _) (Nat.succ_pos _)
  | @join u v i j _ _ ih₁ ih₂ =>
    intro a b x R hw hR
    obtain ⟨l,hu,hv⟩ := hw.divide
    rw [Nat.add_mul,Nat.add_mul,trail,List.map_append]
    exact (ih₁ hu hR).join (ih₂ hv hR) hu.visits hv.visits h.increasing hR
  | @trial τ gs Y t ds Λ l hm hu hb _ ih =>
    intro a b x R hw hR ha
    obtain ⟨hsub,ht,fs,es,p,hn,hd,hr⟩ :=
      h.groups G A H T x B U β τ gs ds Y t Λ h.data hw hm hu hb
    rw [show (l+1)*(k+1)=l*(k+1)+k+1 by rw [Nat.succ_mul,Nat.add_assoc]]
    apply bisect (l := Y.item.last) hR
    · intro R' hR' hit
      exact extend_choice (h.hit hR' hsub ht hr hn hd hit ha)
        (Nat.le_add_left ..) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    intro R' hR' miss
    exact h.miss hw ih hR' miss ha
  | widen _ hle ih =>
    intro a b x R hw hR
    exact (ih hw hR).grow (Nat.mul_le_mul_right _ hle) (Nat.mul_le_mul_right _ hle)

theorem detecting_schedule : DetectingSchedule := by
  intro d P n W g L c r e k a b G A H T B U β μ R x w hr ha hw hR
  have hh := hr.respond (mark_schedule _ _ _ w) hw hR (Nat.lt_succ_of_le ha)
  rw [Nat.add_sub_cancel] at hh
  exact hh

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
