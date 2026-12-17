import Proofs.Upper.TrialAnswers.Success

/-! A failed trial stores the original prefix through the tested
visit. Its remaining word has the old active set and its own
schedule. The bisection is charged once across both outcomes. -/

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

theorem trial_miss (h : TrialRules G A H Z T B U P n J N c r e f s g μ)
    (hw : Region G A (silentSpace H A.waiting) Z T x B U n J kinds funds a b y
      (u ++ Y::v))
    (ht : Response G A H Z T x B U n J N c r s μ kinds v i)
    (hσ : 1/2 + kinds.card*fraction J ≤ σ) (hσ' : σ ≤ 1)
    (hR : Monotone R₀) (hmiss : ¬ AllRaised G A (R₀ 0) Y.item.last) :
    let w := u ++ Y::v
    PendingChoice G A (Z.part (units N (i+1))) (silentSpace H A.waiting) T funds
      (w.length*fraction J) (σ • y) a b (scaled σ (moves (trail w))) c (r-1) μ R₀
      (i*trialWidth d P s + elementary s (d+P)) ((i+1)*(J+1)) := by
  intro w
  have he : w = (u++[Y])++v := by simp [w]
  change Region _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w at hw
  rw [he] at hw
  obtain ⟨l,hpre,hpost⟩ := hw.divide h.data.space
  have hv := hpre.visits
  rw [trail,List.map_append,List.map_singleton] at hv
  obtain ⟨j,hj,hl⟩ := hv.divide
  obtain ⟨_,hvalid,he'⟩ := hl.bounds
  have he'' := end_eq he' (.nil _)
  subst l
  have hz := hpre.ready.mono (creditSize_ge J)
  rw [Nat.add_sub_cancel] at hz
  have hm : a < Y.item.last+1 := hpre.visits.nonnil (by simp [trail])
  have ho := hpre.visits.source hm
  rw [Nat.add_sub_cancel] at ho
  have h₁ := pending_failure (N := N) G A H Z T funds _ σ y _ μ R₀
    h.index h.joint h.scene h.small h.range (h.data.parts.trans (creditSize_ge J))
    (le_refl 1) (Nat.succ_pos _) (grant_nonneg (u++[Y]) J)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (response_positive hσ)) hσ'
    hvalid.end_le hmiss ho hpre.paid hz hR h.increasing h.stored
  have h₂ := ht _ funds σ R₀ hpost hσ hσ' hR
  have h₃ := h₁.join h₂ h.increasing hR (grant_nonneg _ _) (grant_nonneg _ _)
    (by positivity) (units_nonneg N i)
  rw [he,trail,List.map_append,moves_append,List.length_append,Nat.cast_add,
    add_mul,units_add,add_comm (units N i)]
  apply h₃.relax
  · rw [Nat.zero_add];exact Nat.le_add_right ..
  rw [Nat.succ_mul]
  omega

theorem trial_answers : TrialAnswers := by
  classical
  intro d P n J N c r e f s g i G A H Z T x B U μ D τ gs hs Y t Λ tag us answer
    h hm hu hb ha ht a b y funds σ R V hw hσ hσ' hR
  have he : (i+1)*trialWidth d P s =
      i*trialWidth d P s + elementary s (d+P) + 1 := by
    rw [Nat.succ_mul,trialWidth,Nat.add_assoc]
  rw [he]
  apply pending_trial (t := Y.item.last) _ _ _ _ _ _ _ _ _ _ _ hR
  · exact fun _ hR hit => trial_hit h hw hm hu hb ha hσ hσ' hR hit
  exact fun _ hR hmiss => trial_miss h hw ht hσ hσ' hR hmiss

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
