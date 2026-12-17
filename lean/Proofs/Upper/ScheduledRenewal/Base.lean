import Statements.ScheduledRenewal
import Proofs.Upper.TrialAnswers.Theorem
import Proofs.Upper.MarkSchedule.Theorem

/-! The non-trial rules. At a terminal word no active mark
is left, so all its calls have already been funded. -/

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

namespace Response

theorem plain (h : TrialRules G A H Z T B U P n J N c r e f s g μ)
    (hp : Only (active (silentSpace H A.waiting) T x B kinds) ∅ w)
    (hi : 1 ≤ i) :
    Response G A H Z T x B U n J N c r s μ kinds w i := by
  intro a b y funds σ R V hw hσ hσ' _
  have h₁ := hw.covered.inOrder hp hw.recorded hw.visits
  have h₂ : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*(r-1)+2 := by
    have := h.index
    have := h.range
    omega
  have h₃ : w.length ≤ i*(J+1) := (hw.length.trans (Nat.le_succ _)).trans
    (Nat.le_mul_of_pos_left _ hi)
  apply PendingChoice.fixed
  intro k l
  have hs := funded_fragments (h := R l) G A H (Z.part (units N i)) T x y funds
    (trail w) (fraction J) σ h.joint h.scene h.small h₂
    (hw.ready.funded.part (units_nonneg ..)) hw.shift h.width
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (response_positive hσ)) hσ'
    (fraction.pos J) (fraction.unit J) (fraction.reciprocal le_rfl)
    h₁ hw.paid (h.lower (R k))
  rw [show (trail w).length = w.length by simp [trail]] at hs
  exact hs.relax le_rfl (Nat.mul_le_mul_right _ h₃) le_rfl le_rfl

theorem single (h : TrialRules G A H Z T B U P n J N c r e f s g μ)
    (hi : 1 ≤ i) (hi' : i ≤ N+1) (Y : View d P) :
    Response G A H Z T x B U n J N c r s μ kinds [Y] i := by
  intro a b y funds σ R V hw hσ hσ' hR
  obtain ⟨rfl,hv,he⟩ := hw.visits.bounds
  have hb := end_eq he (.nil _)
  subst b
  have hz := hw.ready.mono (creditSize_ge J)
  have hp := hw.paid
  simp only [trail,List.map_singleton,moves_cons,moves_nil,List.append_nil,
    List.length_singleton,Nat.cast_one,one_mul,Nat.add_sub_cancel] at hz hp ⊢
  have h₁ := pending_single (funds := funds) h.index h.joint h.scene h.small h.range
    (h.data.parts.trans (creditSize_ge J)) hi hi' (fraction.pos J).le
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (response_positive hσ)) hσ'
    hv hp hz h.test hR
  exact h₁.relax (Nat.mul_pos hi (Nat.succ_pos _)) (Nat.mul_pos hi (Nat.succ_pos _))

theorem join (h : TrialRules G A H Z T B U P n J N c r e f s g μ)
    (h₁ : Response G A H Z T x B U n J N c r s μ kinds u i)
    (h₂ : Response G A H Z T x B U n J N c r s μ kinds v i') :
    Response G A H Z T x B U n J N c r s μ kinds (u++v) (i+i') := by
  intro a b y funds σ R V hw hσ hσ' hR
  obtain ⟨l,hu,hv⟩ := hw.divide h.data.space
  have hpre := h₁ _ _ _ _ hu hσ hσ' hR
  have hpost := h₂ _ _ _ _ hv hσ hσ' hR
  simp only [List.length_append,Nat.cast_add,add_mul,trail,List.map_append,moves_append,add_div]
  exact hpre.join hpost h.increasing hR (grant_nonneg _ _) (grant_nonneg _ _)
    (units_nonneg ..) (units_nonneg ..)

end Response

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
