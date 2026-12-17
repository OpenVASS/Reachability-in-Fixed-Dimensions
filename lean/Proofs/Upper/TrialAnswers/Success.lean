import Proofs.Upper.TrialAnswers.Ordinary

/-! A successful trial pairs an immediate ordinary call with
the call on fewer types. It spends a single extra allocation
and returns every payment except the one it discharges. -/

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

theorem trial_sites (hds : (F::ds).length ≤ J) (hx : 1 ≤ X) (i : ℕ) :
    X + i*(J+1)*X + (F::ds).length ≤ (i+1)*(J+1)*X := by
  have h := hds.trans (Nat.le_mul_of_pos_right J hx)
  rw [Nat.succ_mul,Nat.add_mul,Nat.succ_mul J X]
  omega

open scoped Classical in
theorem trial_hit (h : TrialRules G A H Z T B U P n J N c r e f s g μ)
    (hw : Region G A (silentSpace H A.waiting) Z T x B U n J kinds funds a b y
      (gs.flatten ++ Y::(t++hs.flatten)))
    (hm : Marked (active (silentSpace H A.waiting) T x B kinds) τ (gs++(Y::t)::hs))
    (hu : Uses (gapLabel B τ) Λ (gs++(Y::t)::hs))
    (hb : Greedy.Blocks (gapLabel B τ) Λ (T.card+2) ((Y::t)::hs))
    (hs' : τ ∈ kinds → Response G A H Z T x B U n J N c r s μ (kinds.erase τ) gs.flatten i)
    (hσ : 1/2 + kinds.card*fraction J ≤ σ) (hσ' : σ ≤ 1)
    (hR : Monotone R₀) (hit : ∀ j, AllRaised G A (R₀ j) Y.item.last) :
    let w := gs.flatten ++ Y::(t++hs.flatten)
    PendingChoice G A (Z.part (units N (i+1))) (silentSpace H A.waiting) T funds
      (w.length*fraction J) (σ • y) a b (scaled σ (moves (trail w))) c (r-1) μ R₀
      (i*trialWidth d P s + elementary s (d+P)) ((i+1)*(J+1)) := by
  intro w
  obtain ⟨hτ,hr,β,qs,fs,ds,⟨F,cap,had,hpos⟩,hβ,hβ',he,hzero,hout,hprefix,
    heq,hword,hfs,hds,hv,hprot⟩ :=
    h.support G A H Z T x y B U kinds funds τ gs hs Y t Λ h.data hw hm hu hb
  change F = Y.item at he
  subst F
  have hstep : 1/2 + (kinds.erase τ).card*fraction J ≤ σ-β := by
    apply fraction.step _ hβ'
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,Finset.card_erase_add_one hτ]
    exact hσ
  have ha := h.ordinary_choice hr hprot.visits hprot.pools hfs hprot.paid hR
  have hp := hs' hτ y _ (σ-β) R₀ hprefix hstep (by linarith only [hβ,hσ']) hR
  have hb' : 0 < b := (Nat.zero_le _).trans_lt (hv.nonnil (by simp))
  have hv' : Visits G A Y.item.first (b-1+1) (Y.item::ds) := by
    rw [Nat.sub_add_cancel hb']
    exact hv
  intro p q z hlen
  rw [Nat.add_comm (i*_),Nat.add_assoc] at hlen
  obtain ⟨u,v,⟨hu,hv,hw'⟩,h₁⟩ := ha p q (i*trialWidth d P s+z) hlen
  obtain ⟨j,l,⟨hj,hl,hw''⟩,h₂⟩ := hp u v z hw'
  rw [one_mul] at h₁
  have hl' := h.increasing (hR hj)
  have h₁' := h₁.relax le_rfl hl' hl' (hR hl)
  rw [← heq] at h₂
  have h₃ := pending_success G A Z _ T τ.1 y funds ⟨Y.item,cap,had,hpos⟩ qs fs ds
    (gs.flatten.length*fraction J) (σ-β) β (1/((N:ℝ)+1)) (units N i) (B.high τ.2.1)
    (grant_nonneg _ _) (grant_upper hprefix.length) (response_positive hstep) hβ
    (by positivity) (units_nonneg _ _) hzero hout (h.positive (R₀ j)) (h.cap _) hv'
    (hit l) hprot h₁' h₂
  rw [add_sub_cancel, hword,← trial_units] at h₃
  have hlw : gs.flatten.length ≤ w.length := by
    unfold w
    rw [List.length_append]
    omega
  have h₄ := h₃.widen (grant_nonneg _ _)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlw) (fraction.pos _).le)
  exact ⟨j,l,⟨hu.trans hj,hl.trans hv,hw''⟩,
    (h₄.sub le_rfl (Nat.sub_le _ _)).relax le_rfl
      (trial_sites (hds.trans h.data.size) (h.positive _) i) le_rfl le_rfl⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
