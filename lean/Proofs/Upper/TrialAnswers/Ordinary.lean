import Statements.TrialAnswers
import Proofs.Upper.MarkedSupport.Theorem

/-! The retained prefix permits an immediate ordinary call.
If it has no visits, no test or site is needed. -/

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

namespace TrialRules

theorem test (h : TrialRules G A H Z T B U P n J N c r e f s g μ) :
    Reservation.Test d (creditSize J) P e μ :=
  ⟨h.increasing,h.cap,h.positive,h.stored⟩

theorem fits (h : TrialRules G A H Z T B U P n J N c r e f s g μ) :
    n ≤ creditSize J := by
  have hn : n ≤ supportSize d n :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*d+4))
  exact (hn.trans h.data.size).trans (creditSize_ge J)

theorem ordinary_choice (h : TrialRules G A H Z T B U P n J N c r e f s g μ)
    (hd : rankOn (silentSpace H A.waiting) R + 1 =
      rankOn (silentSpace H A.waiting) T)
    (hv : Visits G A a b fs) (hp : PoolsAt G A fs) (hl : fs.length ≤ n)
    (hq : Ledger.Paid R y (moves fs)) (hR : Monotone R₀) :
    RankSelection.Choice G A R y a b (moves fs) c (r-1) μ R₀ (elementary s (d+P)) 1 := by
  intro p q z hw
  by_cases he : fs = []
  · subst fs
    refine ⟨p,q,⟨le_rfl,le_rfl,
      (Nat.add_le_add_left (Scan.width_mono _ (Nat.le_add_left z _)) _).trans hw⟩,?_⟩
    exact RankSelection.Plan.fixed (N := 0) ⟨[],.nil hv.le,le_rfl,.refl _,hq⟩ (Nat.zero_le _)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
    ((Nat.zero_le _).trans_lt (hv.nonnil he)))
  have ha : After r (rankOn H A.waiting) (silentSpace H A.waiting) R := by
    unfold After
    have h' := h.range
    omega
  obtain ⟨i,l,hw',hh⟩ := h.ordinary G A H R y fs R₀ h.scene ha h.width
    (Nat.le_of_lt_succ (hv.nonnil he)) hv hp (hl.trans (h.fits.trans (Nat.le_succ _)))
    hq hR p q z hw
  refine ⟨i,l,hw',?_⟩
  rw [one_mul]
  apply NestedWindows.map (hh.relax le_rfl (h.immediate _) (h.immediate _) le_rfl)
  exact fun _ _ _ _ h' => h'.mono le_rfl (Nat.le_succ _)

end TrialRules

theorem response_positive (hl : 1/2 + (i:ℝ)*fraction J ≤ σ) : 1/2 ≤ σ :=
  (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (fraction.pos _).le)).trans hl

theorem grant_upper (h : w.length ≤ J) : (w.length:ℝ)*fraction J ≤ 1/2 :=
  fraction.half (h.trans (Nat.le_succ _))

theorem grant_nonneg (w : List (View d P)) (J : ℕ) : 0 ≤ (w.length:ℝ)*fraction J :=
  mul_nonneg (Nat.cast_nonneg _) (fraction.pos _).le

theorem trial_units (N i : ℕ) :
    units N (i+1) = 1/((N:ℝ)+1) + units N i := by
  rw [units_add,add_comm]
  simp only [Reservation.units,Nat.cast_one]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
